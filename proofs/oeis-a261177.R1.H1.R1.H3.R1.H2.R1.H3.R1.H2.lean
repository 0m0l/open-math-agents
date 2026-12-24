import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-! An upper bound for the complete neighboring-corner family of the eight-square Delacorte puzzle.
Put the numbered tile 60 at the first square and 30 one boundary step away from its opposite.
No third landmark needs to be fixed. A single set of 32 physical coordinate groups, six
affine centroid charges and 64 seat prices bounds the registered expression by 550319,
below the required 550468. The dynamic programs run over the actual numbered multiples
of each divisor and their possible coordinate sums; the seat prices cancel on a permutation.
The lower bound and full numerical maximum have prior computational precedent in Pavlovsky's
work, as does centered-moment pruning. This proof uses the registered divisor decomposition
due to @thehalvo; it neither claims to discover the numerical answer nor resolves the separate
antipodal family. -/

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
abbrev Seat := Fin 64
abbrev Coord := Fin 8
structure ExtraPrice where
  divisor : ℕ
  axis : Fin 2
  slope : ℤ
  allowance : ℤ
def trueGroup (d : ℕ) : Finset Seat := univ.filter (fun i => d ∣ i.val + 1)
def centered (q : Seat → Coord) (i : Seat) : ℤ := 2*((q i).val:ℤ)-7
theorem wholeDivisorCount : ∀ d : Fin 33, (trueGroup d.val).card = 64/d.val := by
  dsimp only [trueGroup]; decide +kernel
def realMultipleList (d : ℕ) (L : List Seat) : Bool :=
  decide (d ≤ 32 ∧ L.Nodup ∧ L.length=64/d) &&
    L.all (fun t => decide (d ∣ t.val+1))
theorem realMultipleListNames (d : ℕ) (L : List Seat) (ok : realMultipleList d L=true) :
    d ≤ 32 ∧ L.Nodup ∧ L.toFinset = trueGroup d := by
  have pair := Bool.and_eq_true_iff.mp ok
  have raw : d ≤ 32 ∧ L.Nodup ∧ L.length=64/d := of_decide_eq_true pair.1
  rcases raw with ⟨le,nd,len⟩
  refine ⟨le,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    have mem : i∈L := List.mem_toFinset.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true
      (List.all_eq_true.mp pair.2 i mem)⟩
  · have count : (trueGroup d).card=64/d := wholeDivisorCount ⟨d,by omega⟩
    rw [List.toFinset_card_of_nodup nd,count,len]
def physicalPrefix : List Seat → List (Seat × ℕ) → Bool
  | _,[] => true
  | past,(i,d)::xs =>
    (if d=0 then true else realMultipleList d (i::past)) && physicalPrefix (i::past) xs
inductive Issued : List Seat → List (Seat × ℕ) → ℕ → List Seat → Prop where
  | first {past i d xs} (h : d≠0) : Issued past ((i,d)::xs) d (i::past)
  | later {past i e xs d labels} (h : Issued (i::past) xs d labels) :
      Issued past ((i,e)::xs) d labels
theorem prefixIsReal {past xs d labels} (hit : Issued past xs d labels)
    (ok : physicalPrefix past xs = true) :
    d≤32 ∧ labels.Nodup ∧ labels.toFinset=trueGroup d := by
  revert ok
  induction hit with
  | first nz =>
    intro h
    simp only [physicalPrefix,if_neg nz,Bool.and_eq_true_iff] at h
    exact realMultipleListNames _ _ h.1
  | later _ ih =>
    intro h
    exact ih (Bool.and_eq_true_iff.mp h).2
theorem centeredSum (q : Seat → Coord) (labels : List Seat) :
    (labels.map (centered q)).sum =
    2*(((labels.map (fun i => (q i).val)).sum:ℕ):ℤ)-7*(labels.length:ℤ) := by
  induction labels with
  | nil => simp
  | cons i labels ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,ih,centered]
    ring
theorem actualSquaredCharge {past xs d labels} (hit : Issued past xs d labels)
    (ok : physicalPrefix past xs = true) (q : Seat → Coord) :
    (2*(((labels.map (fun i => (q i).val)).sum:ℕ):ℤ)-7*(labels.length:ℤ))^2 =
      (∑ i ∈ trueGroup d, centered q i)^2 := by
  have real := prefixIsReal hit ok
  have total := List.sum_toFinset (centered q) real.2.1
  rw [real.2.2] at total
  rw [← centeredSum, total]
end EightActualSquaredCentroidAtlas
namespace EightOriginalAxisBills
abbrev Seat := Fin 64
abbrev Coord := Fin 8
structure Move where
  tile : Seat
  rent : Coord → ℤ
  charge : ℤ
def price (d : Move) (k s : ℕ) (z : Coord) : ℤ :=
  d.rent z + d.charge*(2*((s+z.val : ℕ):ℤ)-7*((k+1:ℕ):ℤ))^2
def smaller (value : Coord → ℤ) (choices : List Coord) : ℤ :=
  match choices with
  | [] => 0
  | z::zs => (zs.map value).foldl min (value z)
theorem foldFrom (xs : List ℤ) (h : ℤ) : xs.foldl min h ≤ h := by
  induction xs generalizing h with
  | nil => exact le_rfl
  | cons a xs ih => exact (ih (min h a)).trans (min_le_left _ _)
theorem foldAt (xs : List ℤ) (h v : ℤ) (occurs : v ∈ xs) :
    xs.foldl min h ≤ v := by
  induction xs generalizing h with
  | nil => simp at occurs
  | cons a xs ih =>
    rcases List.mem_cons.mp occurs with eq|hit
    · exact (foldFrom xs (min h a)).trans (eq ▸ min_le_right _ _)
    · exact ih (min h a) hit
theorem smallerLE (v : Coord → ℤ) (zs : List Coord) (z : Coord) (mem : z ∈ zs) :
    smaller v zs ≤ v z := by
  cases zs with
  | nil => simp at mem
  | cons a xs =>
    rcases List.mem_cons.mp mem with eq|hit
    · subst z; exact foldFrom (xs.map v) (v a)
    · exact foldAt (xs.map v) (v a) (v z) (List.mem_map.mpr ⟨z,hit,rfl⟩)
def priceTable (menu : Seat → List Coord) : List Move → ℕ → ℕ → ℤ
  | [],_ => fun _ => 0
  | d::ds,k =>
    let tail := priceTable menu ds (k+1)
    let row : Vector ℤ (7*k+1) := Vector.ofFn (fun s =>
      smaller (fun z => price d k s.val z + tail (s.val+z.val)) (menu d.tile))
    fun s => if hs : s<7*k+1 then row[s] else 0
def actualCharge (q : Seat → Coord) : List Move → ℕ → ℕ → ℤ
  | [],_,_ => 0
  | d::ds,k,s => price d k s (q d.tile) + actualCharge q ds (k+1) (s+(q d.tile).val)
theorem tablePaysEveryRealPlacement (M : Seat → List Coord) (q : Seat → Coord)
    (valid : ∀ i, q i ∈ M i) (ds : List Move) (k s : ℕ) (hs : s<7*k+1) :
    priceTable M ds k s ≤ actualCharge q ds k s := by
  induction ds generalizing k s with
  | nil => exact le_rfl
  | cons d ds ih =>
    have limit := (q d.tile).isLt
    have next : s+(q d.tile).val<7*(k+1)+1 := by omega
    change priceTable M (d::ds) k s ≤ price d k s (q d.tile) +
      actualCharge q ds (k+1) (s+(q d.tile).val)
    calc
      _ = smaller (fun z => price d k s z + priceTable M ds (k+1) (s+z.val))
          (M d.tile) := by simp only [priceTable,dif_pos hs,Vector.getElem_ofFn]
      _ ≤ price d k s (q d.tile) + priceTable M ds (k+1) (s+(q d.tile).val) :=
        smallerLE _ _ _ (valid d.tile)
      _ ≤ _ := add_le_add le_rfl (ih (k+1) (s+(q d.tile).val) next)
def leastSome : List ℤ → Option ℤ
  | [] => none
  | h::t => some (t.foldl min h)
theorem leastSomePay {ls : List ℤ} {c : ℤ} (hc : c ∈ ls) :
    ∃ b,leastSome ls=some b ∧ b ≤ c := by
  cases ls with
  | nil => simp at hc
  | cons h t =>
    refine ⟨_,rfl,?_⟩
    rcases List.mem_cons.mp hc with he | he
    · subst c; exact foldFrom t h
    · exact foldAt t h c he
abbrev PrefixPrices := ℕ → Option ℤ
def priorCost (p : PrefixPrices) (d : Move) (k t : ℕ) (z : Coord) : Option ℤ :=
  if z.val ≤ t then (p (t-z.val)).map (fun c => c+price d k (t-z.val) z) else none
def forwardSeat (M : Seat → List Coord) (p : PrefixPrices) (d : Move) (k : ℕ) : PrefixPrices :=
  let v : Vector (Option ℤ) (7*(k+1)+1) := Vector.ofFn (fun t =>
    leastSome ((M d.tile).filterMap (priorCost p d k t.val)))
  fun t => if h : t<7*(k+1)+1 then v[t] else none
theorem forwardSeatPays (M : Seat → List Coord) (p : PrefixPrices) (d : Move) (k s : ℕ)
    (z : Coord) (c : ℤ) (hs : s<7*k+1) (hz : z ∈ M d.tile) (hc : p s=some c) :
    ∃ v,forwardSeat M p d k (s+z.val)=some v ∧ v ≤ c+price d k s z := by
  have t : s+z.val<7*(k+1)+1 := by have := z.isLt; omega
  have e : priorCost p d k (s+z.val) z=some (c+price d k s z) := by
    have le : z.val ≤ s+z.val := by omega
    simp only [priorCost,if_pos le,Nat.add_sub_cancel,hc,Option.map_some]
  simpa only [forwardSeat,dif_pos t,Vector.getElem_ofFn] using
    (leastSomePay (List.mem_filterMap.mpr ⟨z,hz,e⟩))
def throughChair (tail : ℕ → ℤ) (d : Move) (k : ℕ) (p : PrefixPrices) (z : Coord) (s : ℕ) :=
  (p s).map (fun c => c+price d k s z+tail (s+z.val))
def minimumCoord (zs : List Coord) : ℕ := zs.foldl (fun n z => min n z.val) 7
def maximumCoord (zs : List Coord) : ℕ := zs.foldl (fun n z => max n z.val) 0
def corridor (M : Seat → List Coord) : List Move → ℕ → ℕ → ℕ → ℕ → ℤ
  | [],_,_,_ => fun _ => 0
  | d::ds,k,lo,hi =>
    let zs := M d.tile
    let tail := corridor M ds (k+1) (lo+minimumCoord zs) (hi+maximumCoord zs)
    let row : Vector ℤ (hi-lo+1) := Vector.ofFn (fun j =>
      let s := lo+j.val
      smaller (fun z => price d k s z+tail (s+z.val)) zs)
    fun s => if here : lo ≤ s ∧ s ≤ hi ∧ s<7*k+1 then row[s-lo]'(by omega)
      else priceTable M (d::ds) k s
theorem corridorExact (M : Seat → List Coord) (ds : List Move) (k lo hi s : ℕ) :
    corridor M ds k lo hi s=priceTable M ds k s := by
  induction ds generalizing k lo hi s with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : lo ≤ s ∧ s ≤ hi ∧ s<7*k+1
    · have value : lo+(s-lo)=s := by omega
      simp only [corridor,dif_pos h,Vector.getElem_ofFn,value,ih,priceTable,dif_pos h.2.2]
    · simp only [corridor,dif_neg h]
def joinedPhysicalTail (M : Seat → List Coord) (ds : List Move) (k : ℕ)
    (p : PrefixPrices) (d : Move) : ℕ → ℤ :=
  let real := (List.range (7*k+1)).filter (fun j => (p j).isSome)
  corridor M ds (k+1) (real.foldl min (7*k)+minimumCoord (M d.tile))
    (real.foldl max 0+maximumCoord (M d.tile))
theorem joinedPhysicalTailExact (M : Seat → List Coord) (ds : List Move) (k : ℕ)
    (p : PrefixPrices) (d : Move) (s : ℕ) :
    joinedPhysicalTail M ds k p d s=priceTable M ds (k+1) s := corridorExact _ _ _ _ _ _
def joinedQuote (M : Seat → List Coord) (anchor : Seat) :
    List Move → ℕ → PrefixPrices → Coord → ℤ
  | [],k,p => fun _ => (leastSome ((List.range (7*k+1)).filterMap p)).getD 0
  | d::ds,k,p =>
    if d.tile=anchor then
      let tail := joinedPhysicalTail M ds k p d
      let sums := List.range (7*k+1)
      fun z => (leastSome (sums.filterMap (throughChair tail d k p z))).getD 0
    else joinedQuote M anchor ds (k+1) (forwardSeat M p d k)
theorem joinedQuotePays (M : Seat → List Coord) (q : Seat → Coord) (anchor : Seat)
    (valid : ∀ i,q i ∈ M i) (ds : List Move) (k s : ℕ) (p : PrefixPrices) (c : ℤ)
    (hs : s<7*k+1) (hc : p s=some c) :
    joinedQuote M anchor ds k p (q anchor) ≤ c+actualCharge q ds k s := by
  induction ds generalizing k s p c with
  | nil =>
    obtain ⟨b,hb,le⟩ := leastSomePay (List.mem_filterMap.mpr ⟨s,List.mem_range.mpr hs,hc⟩)
    simpa only [joinedQuote,actualCharge,add_zero,hb,Option.getD_some] using le
  | cons d ds ih =>
    let z := q d.tile
    have next : s+z.val<7*(k+1)+1 := by have := z.isLt; omega
    by_cases h : d.tile=anchor
    · let tail := joinedPhysicalTail M ds k p d
      have e : throughChair tail d k p z s=some (c+price d k s z+tail (s+z.val)) := by
        simp only [throughChair,hc,Option.map_some]
      let offers := (List.range (7*k+1)).filterMap (throughChair tail d k p z)
      have member : c+price d k s z+tail (s+z.val) ∈ offers :=
        List.mem_filterMap.mpr ⟨s,List.mem_range.mpr hs,e⟩
      have low : (leastSome offers).getD 0 ≤ c+price d k s z+tail (s+z.val) := by
        obtain ⟨b,hb,pay⟩ := leastSomePay member
        rw [hb]
        exact pay
      have rem := tablePaysEveryRealPlacement M q valid ds (k+1) (s+z.val) next
      have add : c+price d k s z+tail (s+z.val) ≤
          c+(price d k s z+actualCharge q ds (k+1) (s+z.val)) := by dsimp only [tail]; rw [joinedPhysicalTailExact]; omega
      have ident : q anchor=z := congrArg q h.symm
      rw [joinedQuote,if_pos h]
      rw [ident]
      exact low.trans add
    · obtain ⟨v,hv,le⟩ := forwardSeatPays M p d k s z c hs (valid _) hc
      have rem := ih (k+1) (s+z.val) _ v next hv
      simp only [joinedQuote,if_neg h,actualCharge]
      dsimp only [z] at le rem
      omega
def emptyChairLine : PrefixPrices := fun s => if s=0 then some 0 else none
theorem rootJoinedQuotePays (M : Seat → List Coord) (q : Seat → Coord) (i : Seat)
    (valid : ∀ j,q j ∈ M j) (ds : List Move) :
    joinedQuote M i ds 0 emptyChairLine (q i) ≤ actualCharge q ds 0 0 := by
  simpa only [zero_add] using joinedQuotePays M q i valid ds 0 0 emptyChairLine 0 (by decide) (by rfl)
def littleRow (M : Seat → List Coord) : List Move → ℕ → ℕ → ℤ
  | [],_,_ => 0
  | d::ds,k,s => smaller (fun z => price d k s z + littleRow M ds (k+1) (s+z.val)) (M d.tile)
theorem littleRowPays (M : Seat → List Coord) (q : Seat → Coord) (valid : ∀ i,q i∈M i)
    (ds : List Move) (k s : ℕ) : littleRow M ds k s ≤ actualCharge q ds k s := by
  induction ds generalizing k s with
  | nil => exact le_rfl
  | cons d ds ih =>
    exact (smallerLE (fun z => price d k s z + littleRow M ds (k+1) (s+z.val))
      (M d.tile) (q d.tile) (valid _)).trans (add_le_add le_rfl (ih _ _))
def shortRow (M : Seat → List Coord) (ds : List Move) : Bool :=
  decide (ds.foldl (fun n d => min 9 (n*(M d.tile).length)) 1 ≤ 8)
def ordinaryFullRowBill (M : Seat → List Coord) (ds : List Move) : ℤ := if shortRow M ds
  then littleRow M ds 0 0 else corridor M ds 0 0 0 0
theorem ordinaryFullRowBillPays (M : Seat → List Coord) (q : Seat → Coord) (valid : ∀ i,q i∈M i)
    (ds : List Move) : ordinaryFullRowBill M ds ≤ actualCharge q ds 0 0 := by
  unfold ordinaryFullRowBill
  split
  · exact littleRowPays M q valid ds 0 0
  · rw [corridorExact]
    exact tablePaysEveryRealPlacement M q valid ds 0 0 (by decide)
def ordinaryNamedRowBill (M : Seat → List Coord) (a : Seat) (ds : List Move) : Coord → ℤ :=
  if shortRow M ds then fun z => littleRow (fun i => if i=a then [z] else M i) ds 0 0
  else joinedQuote M a ds 0 emptyChairLine
theorem ordinaryNamedRowBillPays (M : Seat → List Coord) (q : Seat → Coord) (a : Seat)
    (valid : ∀ i,q i∈M i) (ds : List Move) : ordinaryNamedRowBill M a ds (q a) ≤ actualCharge q ds 0 0 := by
  unfold ordinaryNamedRowBill
  split
  · apply littleRowPays
    intro i
    by_cases h : i=a
    · subst i; simp
    · simpa only [if_neg h] using valid i
  · exact rootJoinedQuotePays M q a valid ds
structure OneCoordinateInvoice where
  fixed : ℤ
  linear : ℤ
  square : ℤ
  own : Coord → ℤ
def OneCoordinateInvoice.read (v : OneCoordinateInvoice) (z : Coord) : ℤ :=
  v.fixed + v.linear*(z.val:ℤ)+v.square*(z.val:ℤ)^2+v.own z
def OneCoordinateInvoice.post (v : OneCoordinateInvoice) (b c w : ℤ)
    (rent : Coord → ℤ) : OneCoordinateInvoice :=
  ⟨v.fixed+w*b^2,v.linear+2*w*b*c,v.square+w*c^2,fun z => v.own z+rent z⟩
theorem OneCoordinateInvoice.read_post (v : OneCoordinateInvoice) (b c w : ℤ)
    (rent : Coord → ℤ) (z : Coord) :
    (v.post b c w rent).read z = rent z + w*(b+c*(z.val:ℤ))^2+v.read z := by
  dsimp only [OneCoordinateInvoice.read,OneCoordinateInvoice.post]
  ring
def fixedAxis (M : Seat → List Coord) (a : Seat) (ds : List Move) : Bool :=
  ds.all (fun d => decide (d.tile=a ∨ M d.tile=[(M d.tile).headD 0]))
def freeCoordinate (M : Seat → List Coord) (ds : List Move) : Seat :=
  match ds.find? (fun d => (M d.tile).length > 1) with
  | some d => d.tile
  | none => match ds with | [] => 0 | d::_ => d.tile
def onlyAxisInvoice (M : Seat → List Coord) (a : Seat) :
    List Move → ℤ → ℤ → OneCoordinateInvoice
  | [],_,_ => ⟨0,0,0,fun _ => 0⟩
  | d::ds,b,c =>
    if d.tile=a then
      (onlyAxisInvoice M a ds (b-7) (c+2)).post (b-7) (c+2) d.charge d.rent
    else
      let z := (M d.tile).headD 0
      let t := b+2*(z.val:ℤ)-7
      (onlyAxisInvoice M a ds t c).post t c d.charge (fun _ => d.rent z)
theorem actualOneCoordinate (M : Seat → List Coord) (q : Seat → Coord) (a : Seat)
    (valid : ∀ i,q i∈M i) (ds : List Move)
    (fixed : ∀ d ∈ ds, d.tile=a ∨ M d.tile=[(M d.tile).headD 0])
    (k s : ℕ) (b c : ℤ) (line : b+c*((q a).val:ℤ)=2*(s:ℤ)-7*(k:ℤ)) :
    (onlyAxisInvoice M a ds b c).read (q a)=actualCharge q ds k s := by
  induction ds generalizing k s b c with
  | nil => simp [onlyAxisInvoice,OneCoordinateInvoice.read,actualCharge]
  | cons d ds ih =>
    have tail : ∀ e∈ds, e.tile=a ∨ M e.tile=[(M e.tile).headD 0] :=
      fun e he => fixed e (List.mem_cons_of_mem _ he)
    by_cases h : d.tile=a
    · have eq : b-7+(c+2)*((q a).val:ℤ)=2*((s+(q d.tile).val:ℕ):ℤ)-7*((k+1:ℕ):ℤ) := by
        rw [h]; push_cast; linarith
      simp only [onlyAxisInvoice,if_pos h,OneCoordinateInvoice.read_post,actualCharge,price]
      rw [ih tail (k+1) (s+(q d.tile).val) (b-7) (c+2) eq,eq,h]
    · have one := (fixed d (List.mem_cons_self ..)).resolve_left h
      have m := valid d.tile
      rw [one] at m
      have who : q d.tile=(M d.tile).headD 0 := List.mem_singleton.mp m
      let t := b+2*(((M d.tile).headD 0).val:ℤ)-7
      have eq : t+c*((q a).val:ℤ)=2*((s+(q d.tile).val:ℕ):ℤ)-7*((k+1:ℕ):ℤ) := by
        dsimp only [t]; rw [← who]; push_cast; linarith
      simp only [onlyAxisInvoice,if_neg h,OneCoordinateInvoice.read_post,actualCharge,price]
      rw [ih tail (k+1) (s+(q d.tile).val) t c eq,eq,← who]
theorem realAxisEquality (M : Seat → List Coord) (q : Seat → Coord) (valid : ∀ i,q i∈M i)
    (ds : List Move) (a : Seat) (h : fixedAxis M a ds=true) :
    (onlyAxisInvoice M a ds 0 0).read (q a) = actualCharge q ds 0 0 := by
  apply actualOneCoordinate M q a valid ds _ 0 0 0 0 (by ring)
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)
def fullRowBill (M : Seat → List Coord) (ds : List Move) : ℤ :=
  let a := freeCoordinate M ds
  if fixedAxis M a ds then smaller (onlyAxisInvoice M a ds 0 0).read (M a)
  else ordinaryFullRowBill M ds
theorem fullRowBillPays (M : Seat → List Coord) (q : Seat → Coord) (valid : ∀ i,q i∈M i)
    (ds : List Move) : fullRowBill M ds ≤ actualCharge q ds 0 0 := by
  let a := freeCoordinate M ds
  by_cases h : fixedAxis M a ds=true
  · have bound := smallerLE (onlyAxisInvoice M a ds 0 0).read (M a) (q a) (valid a)
    change (if fixedAxis M a ds then smaller (onlyAxisInvoice M a ds 0 0).read (M a) else ordinaryFullRowBill M ds) ≤ _
    rw [if_pos h]
    exact bound.trans_eq (realAxisEquality M q valid ds a h)
  · change (if fixedAxis M a ds then smaller (onlyAxisInvoice M a ds 0 0).read (M a) else ordinaryFullRowBill M ds) ≤ _
    rw [if_neg h]
    exact ordinaryFullRowBillPays M q valid ds
def namedRowBill (M : Seat → List Coord) (named : Seat) (ds : List Move) : Coord → ℤ :=
  let a := freeCoordinate M ds
  if fixedAxis M a ds then
    let row := (onlyAxisInvoice M a ds 0 0).read
    if named=a then row else fun _ => smaller row (M a)
  else ordinaryNamedRowBill M named ds
theorem namedRowBillPays (M : Seat → List Coord) (q : Seat → Coord) (named : Seat)
    (valid : ∀ i,q i∈M i) (ds : List Move) : namedRowBill M named ds (q named) ≤ actualCharge q ds 0 0 := by
  let a := freeCoordinate M ds
  change ((if fixedAxis M a ds then
    (if named=a then (onlyAxisInvoice M a ds 0 0).read else fun _ => smaller (onlyAxisInvoice M a ds 0 0).read (M a))
    else ordinaryNamedRowBill M named ds) (q named)) ≤ _
  by_cases h : fixedAxis M a ds=true
  · rw [if_pos h]
    have eq := realAxisEquality M q valid ds a h
    by_cases who : named=a
    · rw [if_pos who,who]
      exact le_of_eq eq
    · rw [if_neg who]
      exact (smallerLE (onlyAxisInvoice M a ds 0 0).read (M a) (q a) (valid a)).trans_eq eq
  · rw [if_neg h]
    exact ordinaryNamedRowBillPays M q named valid ds
end EightOriginalAxisBills
namespace EightActualSquaredCentroidAtlas
open EightOriginalAxisBills
structure Line where
  tile : Seat
  divisor : ℕ
  rent : Coord → ℤ
def tag (m : Line) : Seat × ℕ := (m.tile,m.divisor)
def weight (scale d : ℕ) : ℤ := if d=0 then 0 else (scale:ℤ)*(d.totient:ℤ)
def rowMove (scale : ℕ) (m : Line) : EightOriginalAxisBills.Move :=
  ⟨m.tile,m.rent,weight scale m.divisor⟩
def tilesSum (q : Seat → Coord) (past : List Seat) : ℕ :=
  (past.map (fun i => (q i).val)).sum
def money (q : Seat → Coord) (m : Line) : ℤ := m.rent (q m.tile)
def squareFee (q : Seat → Coord) (scale d : ℕ) : ℤ :=
  weight scale d * (∑ i ∈ trueGroup d, centered q i)^2
theorem physicalFirstPrice (scale : ℕ) (q : Seat → Coord) (past : List Seat)
    (m : Line) (others : List Line)
    (ok : physicalPrefix past (tag m :: others.map tag) = true) :
    EightOriginalAxisBills.price (rowMove scale m) past.length
      (tilesSum q past) (q m.tile) = money q m + squareFee q scale m.divisor := by
  by_cases hd : m.divisor=0
  · simp [EightOriginalAxisBills.price,rowMove,weight,hd,money,squareFee]
  · have issued : Issued past (tag m :: others.map tag) m.divisor (m.tile::past) :=
      Issued.first hd
    have eq := actualSquaredCharge issued ok q
    change m.rent (q m.tile) + weight scale m.divisor *
      (2*((tilesSum q past + (q m.tile).val : ℕ):ℤ)-7*((past.length+1:ℕ):ℤ))^2 = _
    have atHead :
        (2*((tilesSum q past + (q m.tile).val : ℕ):ℤ)-7*((past.length+1:ℕ):ℤ))^2 =
        (∑ i ∈ trueGroup m.divisor, centered q i)^2 := by
      simpa only [tilesSum,List.map_cons,List.sum_cons,List.length_cons,
        Nat.add_comm (q m.tile).val] using eq
    rw [atHead]
    rfl
theorem allBillsArePhysical (scale : ℕ) (q : Seat → Coord)
    (ds : List Line) (past : List Seat)
    (ok : physicalPrefix past (ds.map tag) = true) :
    EightOriginalAxisBills.actualCharge q (ds.map (rowMove scale)) past.length
        (tilesSum q past) =
      (ds.map (money q)).sum + (ds.map (fun m => squareFee q scale m.divisor)).sum := by
  induction ds generalizing past with
  | nil => simp [EightOriginalAxisBills.actualCharge]
  | cons m ds ih =>
    have next : physicalPrefix (m.tile::past) (ds.map tag) = true :=
      (Bool.and_eq_true_iff.mp ok).2
    have v := ih (m.tile::past) next
    have addPos : tilesSum q past + (q m.tile).val = tilesSum q (m.tile::past) := by
      simp only [tilesSum,List.map_cons,List.sum_cons]
      exact Nat.add_comm _ _
    simp only [List.map_cons,List.sum_cons,EightOriginalAxisBills.actualCharge]
    have tileRead : (rowMove scale m).tile=m.tile := rfl
    simp only [tileRead]
    rw [physicalFirstPrice scale q past m ds ok,addPos]
    change _ + EightOriginalAxisBills.actualCharge q (ds.map (rowMove scale))
      (m.tile::past).length (tilesSum q (m.tile::past)) = _
    rw [v]
    ring
def totalCoord (q : Seat → Coord) (g : Finset Seat) : ℕ :=
  ∑ i ∈ g,(q i).val
theorem totalCoordSmall (q : Seat → Coord) (g : Finset Seat) :
    totalCoord q g < 7*g.card+1 := by
  classical
  calc
    totalCoord q g ≤ ∑ _i ∈ g,(7:ℕ) :=
      Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (q i).isLt)
    _ = g.card*7 := by simp [Finset.sum_const,nsmul_eq_mul]
    _ < 7*g.card+1 := by rw [Nat.mul_comm g.card 7]; exact Nat.lt_succ_self _
theorem trueSignedCoord (q : Seat → Coord) (g : Finset Seat) :
    (∑ i ∈ g,centered q i) = 2*((totalCoord q g:ℕ):ℤ)-7*(g.card:ℤ) := by
  simp only [centered,totalCoord,Nat.cast_sum,Finset.sum_sub_distrib,
    ←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  ring
def centCharge (w a K s : ℤ) := a*(2*s-K)-w*(2*s-K)^2
def suggestedChairPeak (w a K : ℤ) : ℤ :=
  if w=0 then (if 0 ≤ a then K else 0)
  else max 0 (min K ((a+2*w*K+2*w)/(4*w)))
def aroundChairPeak (w a K b : ℤ) : Bool :=
  let v := suggestedChairPeak w a K
  decide (0 ≤ w ∧ 0 ≤ v ∧ v ≤ K ∧ (v=0 ∨ 0 ≤ 2*a-4*w*(2*v-1-K)) ∧
    (v=K ∨ 2*a-4*w*(2*v+1-K) ≤ 0) ∧ centCharge w a K v ≤ b)
theorem chairPeakBounds (w a K b s : ℤ) (hs : 0 ≤ s) (endS : s ≤ K)
    (accepted : aroundChairPeak w a K b=true) : centCharge w a K s ≤ b := by
  let v := suggestedChairPeak w a K
  have ok : 0 ≤ w ∧ 0 ≤ v ∧ v ≤ K ∧ (v=0 ∨ 0 ≤ 2*a-4*w*(2*v-1-K)) ∧
      (v=K ∨ 2*a-4*w*(2*v+1-K) ≤ 0) ∧ centCharge w a K v ≤ b :=
    of_decide_eq_true accepted
  rcases ok with ⟨hw,hv,top,left,right,cap⟩
  apply le_trans _ cap
  have diff : centCharge w a K v-centCharge w a K s=(v-s)*(2*a-4*w*(v+s-K)) := by
    unfold centCharge; ring
  rcases lt_trichotomy s v with L|E|R
  · have gap : 0 ≤ v-1-s := by omega
    have slope : 0 ≤ 2*a-4*w*(2*v-1-K) := left.resolve_left (by omega)
    have better : 0 ≤ 2*a-4*w*(v+s-K) := by nlinarith only [slope,mul_nonneg hw gap]
    have pos := mul_nonneg (sub_nonneg.mpr L.le) better
    omega
  · rw [E]
  · have gap : 0 ≤ s-v-1 := by omega
    have slope : 2*a-4*w*(2*v+1-K) ≤ 0 := right.resolve_left (by omega)
    have better : 2*a-4*w*(v+s-K) ≤ 0 := by nlinarith only [slope,mul_nonneg hw gap]
    have pos := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr R.le) better
    omega
def allowanceOK (scale : ℕ) (e : ExtraPrice) : Bool :=
  decide (0 < e.divisor ∧ e.divisor ≤ 32) &&
    aroundChairPeak (weight scale e.divisor) e.slope (7*((trueGroup e.divisor).card:ℤ)) e.allowance
theorem originalAffinePays (q : Seat → Coord) (scale : ℕ) (e : ExtraPrice)
    (ok : allowanceOK scale e = true) :
    e.slope*(∑ i ∈ trueGroup e.divisor,centered q i) -
      squareFee q scale e.divisor  ≤  e.allowance := by
  let g := trueGroup e.divisor
  have upper : (totalCoord q g : ℤ) ≤ 7*(g.card:ℤ) := by
    exact_mod_cast (Nat.le_of_lt_succ (totalCoordSmall q g))
  have certified := (Bool.and_eq_true_iff.mp ok).2
  have h := chairPeakBounds (weight scale e.divisor) e.slope (7*(g.card:ℤ))
    e.allowance (totalCoord q g:ℤ) (by exact_mod_cast (Nat.zero_le _)) upper certified
  rw [squareFee,trueSignedCoord]
  exact h
abbrev Axis := Fin 2
abbrev Key := Axis × ℕ
def allKeys : Finset Key := (univ : Finset Axis) ×ˢ Icc 1 32
def coordinate (a : Axis) (s : Seat) : Coord :=
  if a=0 then ⟨s.val/8,by have := s.isLt; omega⟩ else ⟨s.val%8,Nat.mod_lt _ (by decide)⟩
def atAxis (q : Seat → Seat) (a : Axis) (i : Seat) : Coord := coordinate a (q i)
def realFee (scale : ℕ) (q : Seat → Seat) (k : Key) : ℤ :=
  squareFee (atAxis q k.1) scale k.2
def mass (i : Seat) : ℤ := (#[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224] : Array ℤ)[i.val]?.getD 0
theorem eightDivisorSize : ∀ d : Fin 33,(trueGroup d.val).card=64/d.val := by
  dsimp only [trueGroup]; decide +kernel
theorem massAsSum (i : Seat) :
    mass i = ∑ d ∈ Icc 1 32, if i∈trueGroup d then (d.totient:ℤ)*((trueGroup d).card:ℤ) else 0 := by
  have explicit : ∀ j : Seat,mass j = ∑ d ∈ Icc 1 32,
      if d∣j.val+1 then (d.totient:ℤ)*((64/d:ℕ):ℤ) else 0 := by
    dsimp only [mass]; decide +kernel
  rw [explicit i]
  apply Finset.sum_congr rfl
  intro d hd
  have le := (Finset.mem_Icc.mp hd).2
  have size : (trueGroup d).card=64/d := eightDivisorSize ⟨d,by omega⟩
  rw [size]
  simp only [trueGroup,Finset.mem_filter,Finset.mem_univ,true_and]
def radius (s : Seat) : ℤ :=
  (2*((coordinate 0 s).val:ℤ)-7)^2 + (2*((coordinate 1 s).val:ℤ)-7)^2
def boardValue (q : Seat → Seat) : ℤ :=
  (∑ i : Seat,mass i*radius (q i)) - ∑ k ∈ allKeys,realFee 1 q k
theorem feeNonnegative (scale : ℕ) (q : Seat → Seat) (k : Key) : 0 ≤ realFee scale q k := by
  simp only [realFee,squareFee,weight]
  split <;> positivity
theorem scaleFee (scale : ℕ) (q : Seat → Seat) (k : Key) :
    realFee scale q k = (scale:ℤ)*realFee 1 q k := by
  simp only [realFee,squareFee,weight,Nat.cast_one]
  split <;> ring
theorem subsetFitsWholeBudget (scale : ℕ) (q : Seat → Seat) (ks : List Key)
    (unique : ks.Nodup) (within : ∀ k ∈ ks, k ∈ allKeys) :
    (ks.map (realFee scale q)).sum ≤ (scale:ℤ)*∑ k ∈ allKeys,realFee 1 q k := by
  rw [←List.sum_toFinset _ unique,Finset.mul_sum]
  have sub : ks.toFinset ⊆ allKeys := by
    intro k h; exact within k (List.mem_toFinset.mp h)
  calc
    _ ≤ ∑ k ∈ allKeys,realFee scale q k :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => feeNonnegative scale q k)
    _ = _ := Finset.sum_congr rfl (fun k _ => scaleFee scale q k)
def runningKeys (axis : Axis) : List Line → List Key
  | [] => []
  | m::rest => if m.divisor=0 then runningKeys axis rest else (axis,m.divisor)::runningKeys axis rest
theorem actualBilledKeys (scale : ℕ) (q : Seat → Seat) (axis : Axis) (ds : List Line) :
    (ds.map (fun m => squareFee (atAxis q axis) scale m.divisor)).sum =
      ((runningKeys axis ds).map (realFee scale q)).sum := by
  induction ds with
  | nil => rfl
  | cons m ds ih =>
    by_cases hz : m.divisor=0
    · simp only [runningKeys,if_pos hz,List.map_cons,List.sum_cons]
      have zeroFee : squareFee (atAxis q axis) scale m.divisor=0 := by
        simp [squareFee,weight,hz]
      rw [zeroFee,zero_add]; exact ih
    · simp only [runningKeys,if_neg hz,List.map_cons,List.sum_cons,ih]
      rfl
abbrev Offered := Seat → List Seat
structure Allocation where
  axis : Axis
  steps : List Line
  anchor : Seat
def projectedMenu (M : Offered) (a : Axis) (i : Seat) : List Coord :=
  ((M i).map (coordinate a)).dedup
def basicQuote (sc : ℕ) (M : Offered) (g : Allocation) : ℤ :=
  EightOriginalAxisBills.fullRowBill (projectedMenu M g.axis) (g.steps.map (rowMove sc))
def tileQuotes (sc : ℕ) (M : Offered) (g : Allocation) : Coord → ℤ :=
  EightOriginalAxisBills.namedRowBill (projectedMenu M g.axis) g.anchor (g.steps.map (rowMove sc))
def anchoredQuote (sc : ℕ) (M : Offered) (g : Allocation) (s : Seat) : ℤ :=
  tileQuotes sc M g (coordinate g.axis s)
def bestLocalPrice (sc : ℕ) (M : Offered) (g : Allocation) (s : Seat) : ℤ :=
  max (basicQuote sc M g) (anchoredQuote sc M g s)
def realSpending (sc : ℕ) (g : Allocation) (q : Seat → Seat) : ℤ :=
  (g.steps.map (money (atAxis q g.axis))).sum +
    (g.steps.map (fun m => squareFee (atAxis q g.axis) sc m.divisor)).sum
theorem singleAllocatedBound (sc : ℕ) (M : Offered) (q : Seat → Seat)
    (fits : ∀ i,q i∈M i) (g : Allocation) (ok : physicalPrefix [] (g.steps.map tag)=true) :
    bestLocalPrice sc M g (q g.anchor) ≤ realSpending sc g q := by
  have within (i : Seat) : atAxis q g.axis i ∈ projectedMenu M g.axis i :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨q i,fits i,rfl⟩)
  have trueBill := allBillsArePhysical sc (atAxis q g.axis) g.steps [] ok
  apply max_le
  · exact (EightOriginalAxisBills.fullRowBillPays (projectedMenu M g.axis)
      (atAxis q g.axis) within (g.steps.map (rowMove sc))).trans_eq trueBill
  · exact (EightOriginalAxisBills.namedRowBillPays (projectedMenu M g.axis)
      (atAxis q g.axis) g.anchor within (g.steps.map (rowMove sc))).trans_eq trueBill
def content (a : Axis) (s : Seat) : ℤ := 2*((coordinate a s).val:ℤ)-7
structure TileCut where
  tile : Seat
  squares : List Seat
  inside : Bool
def TileCut.fits (t : TileCut) (q : Equiv.Perm Seat) : Prop :=
  if t.inside then q t.tile∈t.squares else q t.tile∉t.squares
def menuFits (M : Offered) (q : Equiv.Perm Seat) := ∀ i,q i∈M i
abbrev SquarePrice := Seat → Seat → ℤ
def collect (q : Seat → Seat) (f : SquarePrice) : ℤ := ∑ i : Seat,f i (q i)
def together (fs : List SquarePrice) (i s : Seat) : ℤ := (fs.map (fun f => f i s)).sum
theorem collectTogether (q : Seat → Seat) (fs : List SquarePrice) :
    collect q (together fs) = (fs.map (collect q)).sum := by
  induction fs with
  | nil => simp [collect,together]
  | cons f fs ih =>
    change (∑ i : Seat,(f i (q i)+together fs i (q i))) = collect q f+(fs.map (collect q)).sum
    rw [Finset.sum_add_distrib,←ih]; rfl
def justThis (j : Seat) (f : Seat → ℤ) (i s : Seat) : ℤ := if i=j then f s else 0
theorem collectThis (q : Seat → Seat) (j : Seat) (f : Seat → ℤ) :
    collect q (justThis j f)=f (q j) := by simp [collect,justThis]
def groupCash (g : Allocation) : SquarePrice :=
  together (g.steps.map (fun m => justThis m.tile (fun s => m.rent (coordinate g.axis s))))
def keyList (gs : List Allocation) := gs.flatMap (fun g => runningKeys g.axis g.steps)
def straightCash (e : ExtraPrice) : SquarePrice := fun i s =>
  if i∈trueGroup e.divisor then e.slope*content e.axis s else 0
def straightKey (e : ExtraPrice) : Key := (e.axis,e.divisor)
theorem oneStraightReceipt (sc : ℕ) (q : Equiv.Perm Seat) (e : ExtraPrice)
    (ok : allowanceOK sc e=true) :
    collect q (straightCash e) - realFee sc q (straightKey e) ≤ e.allowance := by
  have known := originalAffinePays (atAxis q e.axis) sc e ok
  have total : collect q (straightCash e) =
      e.slope*(∑ i∈trueGroup e.divisor,centered (atAxis q e.axis) i) := by
    unfold collect straightCash
    have actual : (univ.filter (fun i : Seat => i∈trueGroup e.divisor))=trueGroup e.divisor := by ext i; simp
    rw [←Finset.sum_filter,actual,Finset.mul_sum]
    rfl
  rw [total]
  exact known
theorem allStraightReceipts (sc : ℕ) (q : Equiv.Perm Seat) (es : List ExtraPrice)
    (ok : ∀ e∈es,allowanceOK sc e=true) :
    collect q (together (es.map straightCash)) -
     ((es.map straightKey).map (realFee sc q)).sum ≤ (es.map ExtraPrice.allowance).sum := by
  induction es with
  | nil => simp [collect,together]
  | cons e es ih =>
    have h := oneStraightReceipt sc q e (ok e (List.mem_cons_self ..))
    have r := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    rw [collectTogether,List.map_map] at r ⊢
    simp only [List.map_cons,List.sum_cons,Function.comp_def] at r ⊢
    linarith
def namedTileRent (a : Axis) (i : Seat) : List Line → List (Seat → ℤ)
  | [] => []
  | m::ms => if i=m.tile then (fun s => m.rent (coordinate a s))::namedTileRent a i ms
    else namedTileRent a i ms
theorem namedTileRentExact (a : Axis) (i s : Seat) (ls : List Line) :
    ((namedTileRent a i ls).map (fun f => f s)).sum =
      together (ls.map (fun m => justThis m.tile (fun z => m.rent (coordinate a z)))) i s := by
  induction ls with
  | nil => rfl
  | cons m ms ih =>
    change _ = justThis m.tile (fun z => m.rent (coordinate a z)) i s+
      together (ms.map (fun v => justThis v.tile (fun z => v.rent (coordinate a z)))) i s
    by_cases h : i=m.tile
    · simp only [namedTileRent,if_pos h,List.map_cons,List.sum_cons,justThis,ih]
    · simp only [namedTileRent,if_neg h,justThis,zero_add,ih]
def writtenRents (gs : List Allocation) (i : Seat) :=
  gs.flatMap (fun g => namedTileRent g.axis i g.steps)
theorem writtenRentsExact (gs : List Allocation) (i s : Seat) :
    ((writtenRents gs i).map (fun f => f s)).sum=together (gs.map groupCash) i s := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (((namedTileRent g.axis i g.steps)++writtenRents gs i).map _).sum =
      groupCash g i s+together (gs.map groupCash) i s
    simpa only [List.map_append,List.sum_append,namedTileRentExact,ih,groupCash]
def namedRows {α : Type} (f : Seat → α) : Seat → α :=
  let v : Vector α 64 := Vector.ofFn f
  fun i => v[i]
theorem namedRowsEq {α : Type} (f : Seat → α) : namedRows f=f := by
  funext i; simp [namedRows]
def tileCashBook (gs : List Allocation) : SquarePrice :=
  let rows := namedRows (writtenRents gs)
  fun i s => ((rows i).map (fun f => f s)).sum
theorem tileCashBookExact (gs : List Allocation) (i s : Seat) :
    tileCashBook gs i s = together (gs.map groupCash) i s := by
  unfold tileCashBook
  rw [namedRowsEq]
  exact writtenRentsExact gs i s
def rawSquare (sc : ℕ) (gs : List Allocation) (es : List ExtraPrice) : SquarePrice :=
  fun i s => (sc:ℤ)*mass i*radius s +
    tileCashBook gs i s-together (es.map straightCash) i s
def onlyChair (M : Offered) (i : Seat) : Option Seat :=
  match M i with | [s] => some s | _ => none
theorem singletonEntryReal (M : Offered) (q : Equiv.Perm Seat) (fits : menuFits M q)
    (i s : Seat) (only : onlyChair M i=some s) : q i=s := by
  have hi := fits i
  cases h : M i with
  | nil => simp [onlyChair,h] at only
  | cons a xs =>
    cases xs with
    | nil => simp [onlyChair,h] at only; subst s; simpa [h] using hi
    | cons b bs => simp [onlyChair,h] at only
def chairFixed (M : Offered) (i : Seat) := (onlyChair M i).isSome
def fixedChair (M : Offered) (i : Seat) : Seat := (onlyChair M i).getD 0
theorem readRealFixed (M : Offered) (q : Equiv.Perm Seat) (fits : menuFits M q)
    (i : Seat) (h : chairFixed M i=true) : q i=fixedChair M i := by
  cases eq : onlyChair M i with
  | none => simp [chairFixed,eq] at h
  | some s => simpa [fixedChair,eq] using singletonEntryReal M q fits i s eq
abbrev ChairPrices := Seat → ℤ
def oneTileIncome (M : Offered) (a : SquarePrice) (v : ChairPrices) (i : Seat) : ℤ :=
  match M i with
  | [] => 0
  | s::ss => ss.foldl (fun u t => max u (a i t-v t)) (a i s-v s)
theorem priceFoldStarts (xs : List Seat) (f : Seat → ℤ) (b : ℤ) :
    b≤xs.foldl (fun u s => max u (f s)) b := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons s ss ih => exact (le_max_left _ _).trans (ih _)
theorem priceFromEveryActualChair (xs : List Seat) (f : Seat → ℤ) (b : ℤ)
    (s : Seat) (mem : s∈xs) : f s≤xs.foldl (fun u t => max u (f t)) b := by
  induction xs generalizing b with
  | nil => simp at mem
  | cons t ts ih =>
    rcases List.mem_cons.mp mem with eq|hit
    · subst s; exact (le_max_right _ _).trans (priceFoldStarts ts f _)
    · exact ih _ hit
theorem oneIncomeSufficient (M : Offered) (a : SquarePrice) (v : ChairPrices) :
    ∀ i s,s∈M i → a i s≤oneTileIncome M a v i+v s := by
  intro i s mem
  cases h : M i with
  | nil => simp [h] at mem
  | cons t ts =>
    rw [h] at mem
    change a i s≤oneTileIncome M a v i+v s
    rw [oneTileIncome,h]
    change a i s ≤ ts.foldl (fun w z => max w (a i z-v z)) (a i t-v t)+v s
    rcases List.mem_cons.mp mem with eq|hit
    · subst s; have := priceFoldStarts ts (fun z => a i z-v z) (a i t-v t); omega
    · have := priceFromEveryActualChair ts (fun z => a i z-v z) (a i t-v t) s hit; omega
def materializePurses (f : ChairPrices) : ChairPrices := namedRows f
theorem materializePursesEq (f : ChairPrices) : materializePurses f=f := namedRowsEq f
def actualTileRow (M : Offered) (a : SquarePrice) (v : ChairPrices) : ChairPrices :=
  materializePurses (oneTileIncome M a v)
theorem rowIncomeSufficient (M : Offered) (a : SquarePrice) (v : ChairPrices) :
    ∀ i s,s∈M i → a i s≤actualTileRow M a v i+v s := by
  unfold actualTileRow
  rw [materializePursesEq]
  exact oneIncomeSufficient M a v
def cashInTwoPockets (u v : ChairPrices) : ℤ := (∑ i : Seat,u i)+(∑ s : Seat,v s)
def safeAccounts (sc : ℕ) (gs : List Allocation) (es : List ExtraPrice) : Bool :=
  gs.all (fun g => physicalPrefix [] (g.steps.map tag)) && es.all (allowanceOK sc) &&
  decide (keyList gs++es.map straightKey).Nodup &&
  (keyList gs++es.map straightKey).all (fun k => decide (k∈allKeys))
def prefixSpending (sc : ℕ) (g : Allocation) (p : Seat → Seat) : ℤ :=
  EightOriginalAxisBills.actualCharge (atAxis p g.axis) (g.steps.map (rowMove sc)) 0 0
theorem prefixIsSpending (sc : ℕ) (g : Allocation) (q : Seat → Seat)
    (ok : physicalPrefix [] (g.steps.map tag)=true) :
    prefixSpending sc g q = realSpending sc g q :=
  allBillsArePhysical sc (atAxis q g.axis) g.steps [] ok
theorem localReads (sc : ℕ) (a : Axis) (p q : Seat → Seat) (ds : List Line) (k s : ℕ)
    (same : ∀ t∈ds, p t.tile=q t.tile) :
    EightOriginalAxisBills.actualCharge (atAxis p a) (ds.map (rowMove sc)) k s =
    EightOriginalAxisBills.actualCharge (atAxis q a) (ds.map (rowMove sc)) k s := by
  induction ds generalizing k s with
  | nil => rfl
  | cons t ts ih =>
    have pos : atAxis p a (rowMove sc t).tile=atAxis q a (rowMove sc t).tile :=
      congrArg (coordinate a) (same t (List.mem_cons_self ..))
    simp only [List.map_cons,EightOriginalAxisBills.actualCharge,pos]
    rw [ih _ _ (fun h hh => same h (List.mem_cons_of_mem _ hh))]
def allMovingChairs (M : Offered) (due : (Seat → Seat) → ℤ) :
    List Seat → List Seat → (Seat → Seat) → ℤ
  | [],_,p => due p
  | i::is,used,p =>
    let seats := (M i).filter (fun s => decide (s∉used))
    (seats.map (fun s => allMovingChairs M due is (s::used) (Function.update p i s))).foldl min
      1000000000000000000
theorem theseChairsContainTheBoard (M : Offered) (q : Equiv.Perm Seat) (fit : menuFits M q)
    (due : (Seat → Seat) → ℤ) (A : List Seat) (C : ℤ)
    (cost : ∀ p : Seat → Seat, (∀ j∈A,p j=q j) → due p=C)
    (todo used : List Seat) (p : Seat → Seat) (nd : todo.Nodup)
    (free : ∀ j∈todo,q j∉used)
    (fixed : ∀ j∈A,j∉todo → p j=q j) : allMovingChairs M due todo used p≤C := by
  induction todo generalizing used p with
  | nil => exact le_of_eq (cost p (fun j hj => fixed j hj (by simp)))
  | cons i is ih =>
    let f := fun s => allMovingChairs M due is (s::used) (Function.update p i s)
    let choices := (M i).filter (fun s => decide (s∉used))
    have qi : q i∈choices := List.mem_filter.mpr
      ⟨fit i,decide_eq_true (free i (List.mem_cons_self ..))⟩
    have pay := EightOriginalAxisBills.foldAt (choices.map f) 1000000000000000000
      (f (q i)) (List.mem_map.mpr ⟨q i,qi,rfl⟩)
    apply pay.trans
    apply ih (q i::used) (Function.update p i (q i)) (List.nodup_cons.mp nd).2
    · intro j hj mem
      rcases List.mem_cons.mp mem with eq|hit
      · have ji := q.injective eq
        subst j; exact (List.nodup_cons.mp nd).1 hj
      · exact free j (List.mem_cons_of_mem _ hj) hit
    · intro j hj notIn
      by_cases ji : j=i
      · subst j; simp
      · rw [Function.update_of_ne ji]
        exact fixed j hj (by simpa [ji] using notIn)
def pairedTiles (a b : Allocation) : List Seat :=
  ((a.steps.map Line.tile)++(b.steps.map Line.tile)).dedup
def pairedBill (sc : ℕ) (M : Offered) (a b : Allocation) : ℤ :=
  let ids := pairedTiles a b
  let moving := ids.filter (fun i => !(chairFixed M i))
  allMovingChairs M (fun p => prefixSpending sc a p+prefixSpending sc b p) moving [] (fixedChair M)
theorem pairIsARealBound (sc : ℕ) (M : Offered) (q : Equiv.Perm Seat) (fit : menuFits M q)
    (a b : Allocation) (oa : physicalPrefix [] (a.steps.map tag)=true)
    (ob : physicalPrefix [] (b.steps.map tag)=true) :
    pairedBill sc M a b≤realSpending sc a q+realSpending sc b q := by
  let ids := pairedTiles a b
  refine theseChairsContainTheBoard M q fit (fun p => prefixSpending sc a p+prefixSpending sc b p)
    ids _ ?_ (ids.filter (fun i => !(chairFixed M i))) [] (fixedChair M) ?_ ?_ ?_
  · intro p all
    have aEq : prefixSpending sc a p=prefixSpending sc a q := by
      apply localReads; intro t ht
      exact all _ (List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩)))
    have bEq : prefixSpending sc b p=prefixSpending sc b q := by
      apply localReads; intro t ht
      exact all _ (List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩)))
    exact congrArg₂ (·+·) (aEq.trans (prefixIsSpending sc a q oa))
      (bEq.trans (prefixIsSpending sc b q ob))
  · exact (List.nodup_dedup _).filter _
  · simp
  · intro j hj hn
    have yes : chairFixed M j=true := by
      cases h : chairFixed M j with
      | true => rfl
      | false => exact False.elim (hn (List.mem_filter.mpr ⟨hj,by simp [h]⟩))
    exact (readRealFixed M q fit j yes).symm
def physicalDebits (sc : ℕ) (M : Offered) (P : List (ℕ × ℕ)) :
    List Allocation → ℕ → ℤ
  | [],_ => 0
  | [a],_ => basicQuote sc M a
  | a::b::t,n =>
    (if (n,n+1)∈P then pairedBill sc M a b else basicQuote sc M a+basicQuote sc M b)
      + physicalDebits sc M P t (n+2)
theorem simpleQuoteLE (sc : ℕ) (M : Offered) (q : Equiv.Perm Seat) (fit : menuFits M q)
   (a : Allocation) (ok : physicalPrefix [] (a.steps.map tag)=true) :
   basicQuote sc M a≤realSpending sc a q :=
  (le_max_left _ _).trans (singleAllocatedBound sc M q fit a ok)
theorem physicalDebitsLE (sc : ℕ) (M : Offered) (q : Equiv.Perm Seat) (fit : menuFits M q)
    (P : List (ℕ × ℕ)) : ∀ (gs : List Allocation) (n : ℕ),
    (∀ g∈gs,physicalPrefix [] (g.steps.map tag)=true) →
    physicalDebits sc M P gs n ≤ (gs.map (fun g => realSpending sc g q)).sum
  | [],_,_ => le_rfl
  | [a],_,ok => by simpa [physicalDebits] using simpleQuoteLE sc M q fit a (ok a (by simp))
  | a::b::t,n,ok => by
    have A := ok a (by simp)
    have B := ok b (by simp)
    have other := physicalDebitsLE sc M q fit P t (n+2) (fun g hg =>
      ok g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)))
    have first : (if (n,n+1)∈P then pairedBill sc M a b else basicQuote sc M a+basicQuote sc M b)
        ≤ realSpending sc a q+realSpending sc b q := by
      split
      · exact pairIsARealBound sc M q fit a b A B
      · exact add_le_add (simpleQuoteLE sc M q fit a A) (simpleQuoteLE sc M q fit b B)
    simpa only [physicalDebits,List.map_cons,List.sum_cons,add_assoc] using add_le_add first other
theorem trueDebitsAreCollected (sc : ℕ) (q : Equiv.Perm Seat) (gs : List Allocation) :
    (gs.map (fun g => realSpending sc g q)).sum =
    collect q (together (gs.map groupCash))+((keyList gs).map (realFee sc q)).sum := by
  induction gs with
  | nil => simp [collect,together,keyList]
  | cons g gs ih =>
    have moneyEq : collect q (groupCash g)=(g.steps.map (money (atAxis q g.axis))).sum := by
      rw [groupCash,collectTogether,List.map_map]
      simp only [Function.comp_def,collectThis]; rfl
    rw [collectTogether,List.map_map] at ih ⊢
    simp only [List.map_cons,List.sum_cons,Function.comp_def,keyList,List.flatMap_cons,
      List.map_append,List.sum_append] at ih ⊢
    rw [ih,moneyEq,←actualBilledKeys]
    unfold realSpending
    ring
def joinedLimit (M : Offered) (sc : ℕ) (gs : List Allocation) (es : List ExtraPrice)
    (P : List (ℕ × ℕ)) (v : ChairPrices) : ℤ :=
  cashInTwoPockets (actualTileRow M (rawSquare sc gs es) v) v -
    physicalDebits sc M P gs 0+(es.map ExtraPrice.allowance).sum
theorem joinedLimitPays (M : Offered) (sc : ℕ) (gs : List Allocation) (es : List ExtraPrice)
    (P : List (ℕ × ℕ)) (v : ChairPrices) (q : Equiv.Perm Seat) (fit : menuFits M q)
    (ok : safeAccounts sc gs es=true) : (sc:ℤ)*boardValue q≤joinedLimit M sc gs es P v := by
  simp only [safeAccounts,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at ok
  have gp := physicalDebitsLE sc M q fit P gs 0 ok.1.1.1
  rw [trueDebitsAreCollected] at gp
  have aff := allStraightReceipts sc q es ok.1.1.2
  have budget := subsetFitsWholeBudget sc q _ ok.1.2 ok.2
  rw [List.map_append,List.sum_append] at budget
  let a := rawSquare sc gs es
  let u := actualTileRow M a v
  have paid : collect q a≤cashInTwoPockets u v := by
    have e : (∑ i : Seat,a i (q i))≤ ∑ i : Seat,(u i+v (q i)) :=
      Finset.sum_le_sum (fun i _ => rowIncomeSufficient M a v i (q i) (fit i))
    simpa only [collect,cashInTwoPockets,Finset.sum_add_distrib,Equiv.sum_comp q v] using e
  have income : collect q a=
      (sc:ℤ)*(∑ j : Seat,mass j*radius (q j))+
      collect q (together (gs.map groupCash))-collect q (together (es.map straightCash)) := by
    unfold a collect rawSquare
    simp only [tileCashBookExact,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [income] at paid
  rw [boardValue,mul_sub]
  change _ ≤ cashInTwoPockets u v-physicalDebits sc M P gs 0+(es.map ExtraPrice.allowance).sum
  linarith
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
def neighborRateCards : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0],#[0,2394,6485,8538,8535,6485,4091,0],#[0,2816,6907,8960,8958,6907,2816,422],#[0,5,2,5,5,0,5,0],#[0,5,0,5,2,0,5,0],#[33970,0,0,0,0,0,0,0],#[3257,0,0,0,0,0,0,0],#[3762,0,0,0,0,0,0,0],#[0,2384,6485,8528,8528,6485,4442,0],#[0,3237,7338,9381,9381,7338,2896,853],#[507,853,512,512,512,507,512,0],#[507,853,507,512,512,507,512,0],#[244,0,0,0,0,0,0,0],#[0,15,43,58,13,42,57,12],#[2,17,45,0,15,44,59,14],#[0,2063,3102,4141,4156,3102,2033,0],#[705,0,15,30,45,15,30,45],#[0,15,30,45,60,75,45,60],#[0,45,90,75,120,105,151,136],#[0,47,32,76,62,106,151,136],#[0,2033,3102,4133,4141,3102,2063,0],#[705,45,30,38,45,30,15,0],#[60,67,75,60,45,30,15,0],#[60,45,53,60,45,30,15,0],#[178,210,2,0,189,377,169,358],#[20,209,0,189,377,376,167,200],#[4940,2774,1427,0,0,1327,2654,3422],#[120,1447,2775,3543,3543,2775,1427,0],#[27826,0,0,0,0,0,0,0],#[411,522,261,0,336,673,412,748],#[0,337,76,412,749,488,227,337],#[4940,2631,1432,0,0,1231,2506,3274],#[125,1400,2632,3400,3400,2632,1432,0],#[5142,3293,1245,989,0,1126,3174,4299],#[71,2119,3244,4370,3381,3125,2048,0],#[233,319,281,0,0,185,286,233],#[0,185,286,286,334,334,53,98],#[228,87,271,271,319,319,281,0],#[0,101,286,286,334,334,53,15],#[0,10,0,20,10,0,10,0],#[10,20,10,0,20,10,20,10],#[4985,3146,1088,48,0,1088,3022,4111],#[76,2009,3098,4187,4139,3098,2058,0],#[233,265,248,0,0,185,168,233],#[32,217,217,265,265,248,0,185],#[279,31,216,216,264,264,247,0],#[48,31,216,216,264,264,16,0],#[60,3317,5212,6932,6932,5167,3401,0],#[60,1955,5212,6932,6932,5167,1766,0],#[5860,190,374,559,559,329,0,185],#[519,190,374,559,559,329,0,185],#[748,419,189,374,558,558,229,0],#[190,375,559,559,330,0,185,370],#[0,3212,5167,6887,6887,5211,3271,60],#[0,1955,5167,6887,6887,5211,2000,60],#[5625,0,184,324,324,184,0,184],#[140,0,185,325,325,185,0,185],#[1280,0,1280,0,0,1280,0,1280],#[0,1280,0,1280,1280,0,1280,0],#[31922,0,0,0,0,0,0,0],#[1714,0,0,0,0,0,0,0],#[1280,1626,1280,0,0,1280,1501,1280],#[346,125,346,1626,1626,346,0,346],#[3293,1877,1536,0,0,1536,1757,3293],#[0,1536,1757,3293,3293,1757,1416,0],#[33970,1536,0,0,0,0,0,0],#[4274,1536,1536,1536,1536,1536,1536,0],#[3293,1882,1536,0,0,1536,1757,3293],#[0,1536,1757,3293,3293,1757,1411,0],#[0,1024,1829,805,805,1829,904,1928],#[0,38,1062,138,1162,1162,138,943],#[2208,2698,1674,0,0,1550,2574,2452],#[246,125,1674,2698,2698,1674,0,490],#[7858,0,0,0,0,0,0,0],#[2738,0,0,0,0,0,0,0],#[4786,0,0,0,0,0,0,0],#[0,6144,9216,11967,11967,9116,6044,0],#[0,2751,8895,11967,11967,8895,2851,0],#[0,5790,8895,11967,11967,9216,6144,0],#[0,6034,9140,12212,12212,9216,6144,244],#[0,3105,9140,12212,12212,9140,2996,244],#[39090,2816,0,1024,1024,0,2816,0],#[13746,2816,5632,4608,4608,5632,2816,0],#[39090,3584,0,1024,1024,0,2816,0],#[14514,3584,6400,5376,5376,6400,3584,0],#[3845,1285,2560,0,0,2560,1285,3845],#[0,2560,1285,3845,3845,1285,2560,0],#[7607,1285,2560,0,0,2560,1285,3845],#[8396,4767,2463,0,0,2533,4837,7141],#[0,2304,4837,7141,7141,4837,2374,70],#[8541,4748,2444,0,0,2319,4623,6927],#[125,2429,4748,7052,7052,4748,2304,0],#[29874,3584,2048,0,0,2048,3584,1870],#[5298,3584,5120,7168,7168,5120,3584,0],#[27826,4608,3072,0,0,3072,4608,5966],#[2482,3840,5376,8448,8448,5376,3840,0]]
def neighborRate (n : ℕ) (u : Coord) : ℤ := ((neighborRateCards[n]?.getD #[])[u.val]?).getD 0
def neighborAccounts : List Allocation := [⟨0,[⟨59,0,neighborRate 0⟩,⟨19,0,neighborRate 1⟩,⟨39,20,neighborRate 2⟩,⟨29,0,neighborRate 0⟩,⟨9,0,neighborRate 3⟩,⟨49,10,neighborRate 4⟩,⟨4,0,neighborRate 5⟩,⟨14,0,neighborRate 6⟩,⟨24,0,neighborRate 7⟩,⟨34,0,neighborRate 0⟩,⟨44,0,neighborRate 0⟩,⟨54,5,neighborRate 0⟩],0⟩,⟨1,[⟨59,0,neighborRate 0⟩,⟨19,0,neighborRate 8⟩,⟨39,20,neighborRate 9⟩,⟨29,0,neighborRate 0⟩,⟨9,0,neighborRate 10⟩,⟨49,10,neighborRate 11⟩,⟨4,0,neighborRate 5⟩,⟨14,0,neighborRate 12⟩,⟨24,0,neighborRate 0⟩,⟨34,0,neighborRate 0⟩,⟨44,0,neighborRate 0⟩,⟨54,5,neighborRate 0⟩],0⟩,⟨0,[⟨23,0,neighborRate 13⟩,⟨47,24,neighborRate 14⟩,⟨59,0,neighborRate 0⟩,⟨11,0,neighborRate 15⟩,⟨35,12,neighborRate 15⟩,⟨29,0,neighborRate 0⟩,⟨5,0,neighborRate 16⟩,⟨17,0,neighborRate 17⟩,⟨41,0,neighborRate 17⟩,⟨53,6,neighborRate 17⟩],0⟩,⟨1,[⟨23,0,neighborRate 18⟩,⟨47,24,neighborRate 19⟩,⟨59,0,neighborRate 0⟩,⟨11,0,neighborRate 20⟩,⟨35,12,neighborRate 20⟩,⟨29,0,neighborRate 0⟩,⟨5,0,neighborRate 21⟩,⟨17,0,neighborRate 22⟩,⟨41,0,neighborRate 22⟩,⟨53,6,neighborRate 23⟩],0⟩,⟨0,[⟨27,0,neighborRate 24⟩,⟨55,28,neighborRate 25⟩,⟨13,0,neighborRate 26⟩,⟨41,14,neighborRate 27⟩,⟨6,0,neighborRate 28⟩,⟨20,0,neighborRate 0⟩,⟨34,0,neighborRate 0⟩,⟨48,0,neighborRate 28⟩,⟨62,7,neighborRate 0⟩],0⟩,⟨1,[⟨27,0,neighborRate 29⟩,⟨55,28,neighborRate 30⟩,⟨13,0,neighborRate 31⟩,⟨41,14,neighborRate 32⟩,⟨6,0,neighborRate 28⟩,⟨20,0,neighborRate 0⟩,⟨34,0,neighborRate 0⟩,⟨48,0,neighborRate 28⟩,⟨62,7,neighborRate 0⟩],0⟩,⟨0,[⟨31,0,neighborRate 0⟩,⟨63,32,neighborRate 0⟩,⟨15,0,neighborRate 33⟩,⟨47,16,neighborRate 34⟩,⟨7,0,neighborRate 35⟩,⟨23,0,neighborRate 36⟩,⟨39,0,neighborRate 37⟩,⟨55,8,neighborRate 38⟩],0⟩,⟨1,[⟨31,0,neighborRate 39⟩,⟨63,32,neighborRate 40⟩,⟨15,0,neighborRate 41⟩,⟨47,16,neighborRate 42⟩,⟨7,0,neighborRate 43⟩,⟨23,0,neighborRate 44⟩,⟨39,0,neighborRate 45⟩,⟨55,8,neighborRate 46⟩],0⟩,⟨0,[⟨17,0,neighborRate 47⟩,⟨35,0,neighborRate 47⟩,⟨53,18,neighborRate 48⟩,⟨8,0,neighborRate 49⟩,⟨26,0,neighborRate 50⟩,⟨44,0,neighborRate 51⟩,⟨62,9,neighborRate 52⟩],0⟩,⟨1,[⟨17,0,neighborRate 53⟩,⟨35,0,neighborRate 53⟩,⟨53,18,neighborRate 54⟩,⟨8,0,neighborRate 55⟩,⟨26,0,neighborRate 56⟩,⟨44,0,neighborRate 56⟩,⟨62,9,neighborRate 56⟩],0⟩,⟨0,[⟨21,0,neighborRate 57⟩,⟨43,22,neighborRate 58⟩,⟨10,0,neighborRate 59⟩,⟨32,0,neighborRate 60⟩,⟨54,11,neighborRate 0⟩],0⟩,⟨1,[⟨21,0,neighborRate 61⟩,⟨43,22,neighborRate 62⟩,⟨10,0,neighborRate 59⟩,⟨32,0,neighborRate 60⟩,⟨54,11,neighborRate 0⟩],0⟩,⟨0,[⟨25,0,neighborRate 63⟩,⟨51,26,neighborRate 64⟩,⟨12,0,neighborRate 65⟩,⟨38,13,neighborRate 66⟩],0⟩,⟨1,[⟨25,0,neighborRate 67⟩,⟨51,26,neighborRate 68⟩,⟨12,0,neighborRate 65⟩,⟨38,13,neighborRate 66⟩],0⟩,⟨0,[⟨29,0,neighborRate 0⟩,⟨59,30,neighborRate 0⟩,⟨14,0,neighborRate 69⟩,⟨44,15,neighborRate 70⟩],0⟩,⟨1,[⟨29,0,neighborRate 0⟩,⟨59,30,neighborRate 0⟩,⟨14,0,neighborRate 71⟩,⟨44,15,neighborRate 72⟩],0⟩,⟨0,[⟨16,0,neighborRate 5⟩,⟨33,0,neighborRate 73⟩,⟨50,17,neighborRate 74⟩],0⟩,⟨1,[⟨16,0,neighborRate 5⟩,⟨33,0,neighborRate 73⟩,⟨50,17,neighborRate 74⟩],0⟩,⟨0,[⟨18,0,neighborRate 28⟩,⟨37,0,neighborRate 75⟩,⟨56,19,neighborRate 0⟩],0⟩,⟨1,[⟨18,0,neighborRate 28⟩,⟨37,0,neighborRate 75⟩,⟨56,19,neighborRate 0⟩],0⟩,⟨0,[⟨20,0,neighborRate 76⟩,⟨41,0,neighborRate 76⟩,⟨62,21,neighborRate 77⟩],0⟩,⟨1,[⟨20,0,neighborRate 78⟩,⟨41,0,neighborRate 79⟩,⟨62,21,neighborRate 80⟩],0⟩,⟨0,[⟨22,0,neighborRate 81⟩,⟨45,23,neighborRate 82⟩],0⟩,⟨1,[⟨22,0,neighborRate 83⟩,⟨45,23,neighborRate 84⟩],0⟩,⟨0,[⟨24,0,neighborRate 85⟩,⟨49,25,neighborRate 86⟩],0⟩,⟨1,[⟨24,0,neighborRate 87⟩,⟨49,25,neighborRate 86⟩],0⟩,⟨0,[⟨26,0,neighborRate 88⟩,⟨53,27,neighborRate 89⟩],0⟩,⟨1,[⟨26,0,neighborRate 90⟩,⟨53,27,neighborRate 91⟩],0⟩,⟨0,[⟨28,0,neighborRate 92⟩,⟨57,29,neighborRate 93⟩],0⟩,⟨1,[⟨28,0,neighborRate 92⟩,⟨57,29,neighborRate 93⟩],0⟩,⟨0,[⟨30,0,neighborRate 94⟩,⟨61,31,neighborRate 95⟩],0⟩,⟨1,[⟨30,0,neighborRate 94⟩,⟨61,31,neighborRate 95⟩],0⟩]
def neighborSlopes : List ExtraPrice := [⟨2,0,0,0⟩,⟨2,1,0,0⟩,⟨3,0,0,(-64)⟩,⟨3,1,0,(-64)⟩,⟨4,0,0,0⟩,⟨4,1,0,0⟩]
def neighborColumn : ChairPrices := fun s => (#[0,357929,243122,193714,193714,243122,357820,559368,357899,194179,112128,75264,75264,112128,194054,358188,243122,112128,45056,16384,16384,45056,112128,243122,193714,75264,16384,0,0,16384,75264,193714,193714,75264,16384,0,0,16384,75264,193714,243122,112128,45056,16384,16384,45056,112128,243122,357810,194060,112128,75264,75264,112128,193935,0,559249,358124,243122,193714,193714,243122,357999,559309] : Array ℤ)[s.val]?.getD 0
def nearPhysicalMenu : Offered := fun i =>
  if i=59 then [0] else if i=29 then [55] else (List.finRange 64).filter (fun s => decide (s≠0 ∧ s≠55))
theorem placesInNeighbor (q : Equiv.Perm Seat) (h : q 59=0) (k : q 29=55) : menuFits nearPhysicalMenu q := by
  intro i
  by_cases a : i=59
  · subst i; simp [nearPhysicalMenu,h]
  · by_cases b : i=29
    · subst i; simp [nearPhysicalMenu,k]
    · have h0 : q i≠0 := fun he => a (q.injective (he.trans h.symm))
      have h55 : q i≠55 := fun he => b (q.injective (he.trans k.symm))
      simpa only [nearPhysicalMenu,if_neg a,if_neg b,List.mem_filter,decide_eq_true_eq] using
        And.intro (List.mem_finRange (q i)) (And.intro h0 h55)
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxRecDepth 8192 in
theorem noteNeighborOwners : safeAccounts 32 neighborAccounts neighborSlopes=true := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
def nearFloorList : List ℤ := [9215, 10656, 4357, 4539, 4111, 4339, 4602, 4426, 7755, 7331, 1600, 1946, 4829, 4829, 2990, 2698, 512, 512, 576, 576, 12351, 12595, 5632, 6400, 3845, 3845, 7141, 7052, 7168, 7168, 8448, 8448]
def nearMeasuredAt : List Allocation → List ℤ → Bool
  | [],[] => true
  | a::xs,v::vs => decide (v≤basicQuote 32 nearPhysicalMenu a) && nearMeasuredAt xs vs
  | _,_ => false
theorem nearAddMeasured (a b : List Allocation) (v w : List ℤ)
    (pa : nearMeasuredAt a v=true) (pb : nearMeasuredAt b w=true) :
    nearMeasuredAt (a++b) (v++w)=true := by
  induction a generalizing v with
  | nil => cases v <;> simp_all [nearMeasuredAt]
  | cons g gs ih =>
    cases v with
    | nil => simp [nearMeasuredAt] at pa
    | cons h hs =>
      have parts := Bool.and_eq_true_iff.mp pa
      exact Bool.and_eq_true_iff.mpr ⟨parts.1,ih hs parts.2⟩
theorem nearMeasuredMoney (gs : List Allocation) (vs : List ℤ) (ok : nearMeasuredAt gs vs=true) :
    vs.sum≤(gs.map (basicQuote 32 nearPhysicalMenu)).sum := by
  induction gs generalizing vs with
  | nil => cases vs <;> simp_all [nearMeasuredAt]
  | cons g gs ih =>
    cases vs with
    | nil => simp [nearMeasuredAt] at ok
    | cons c cs =>
      have pair := Bool.and_eq_true_iff.mp ok
      exact add_le_add (of_decide_eq_true pair.1) (ih cs pair.2)
theorem noNearJointBill : ∀ (gs : List Allocation) (n : ℕ),
    physicalDebits 32 nearPhysicalMenu [] gs n=(gs.map (basicQuote 32 nearPhysicalMenu)).sum
  | [],_ => by simp [physicalDebits]
  | [a],_ => by simp [physicalDebits]
  | a::b::t,n => by simp [physicalDebits,noNearJointBill t (n+2),add_assoc]
def nearCashPart := cashInTwoPockets
    (actualTileRow nearPhysicalMenu (rawSquare 32 neighborAccounts neighborSlopes) neighborColumn) neighborColumn
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem proveActualNeighborPacket0 : nearMeasuredAt ((neighborAccounts.drop 0).take 4) ((nearFloorList.drop 0).take 4)=true := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem proveActualNeighborPacket1 : nearMeasuredAt ((neighborAccounts.drop 4).take 4) ((nearFloorList.drop 4).take 4)=true := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem proveActualNeighborPacket2 : nearMeasuredAt ((neighborAccounts.drop 8).take 4) ((nearFloorList.drop 8).take 4)=true := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem proveActualNeighborPacket3 : nearMeasuredAt ((neighborAccounts.drop 12).take 4) ((nearFloorList.drop 12).take 4)=true := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem proveActualNeighborPacket4 : nearMeasuredAt ((neighborAccounts.drop 16).take 4) ((nearFloorList.drop 16).take 4)=true := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem proveActualNeighborPacket5 : nearMeasuredAt ((neighborAccounts.drop 20).take 4) ((nearFloorList.drop 20).take 4)=true := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem proveActualNeighborPacket6 : nearMeasuredAt ((neighborAccounts.drop 24).take 4) ((nearFloorList.drop 24).take 4)=true := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem proveActualNeighborPacket7 : nearMeasuredAt ((neighborAccounts.drop 28).take 4) ((nearFloorList.drop 28).take 4)=true := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueChairIncome : nearCashPart≤17782854 := by decide +kernel
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
theorem connectNeighborInvoicePage (k : ℕ)
    (part : nearMeasuredAt ((neighborAccounts.drop k).take 4) ((nearFloorList.drop k).take 4)=true)
    (tail : nearMeasuredAt (neighborAccounts.drop (k+4)) (nearFloorList.drop (k+4))=true) :
    nearMeasuredAt (neighborAccounts.drop k) (nearFloorList.drop k)=true := by
  have ga : ((neighborAccounts.drop k).take 4)++(neighborAccounts.drop (k+4))=neighborAccounts.drop k := by
    simpa only [List.drop_drop,Nat.add_comm] using List.take_append_drop 4 (neighborAccounts.drop k)
  have va : ((nearFloorList.drop k).take 4)++(nearFloorList.drop (k+4))=nearFloorList.drop k := by
    simpa only [List.drop_drop,Nat.add_comm] using List.take_append_drop 4 (nearFloorList.drop k)
  rw [←ga,←va]
  exact nearAddMeasured _ _ _ _ part tail
set_option maxRecDepth 8192 in
theorem neighborBillByOriginalPackets : joinedLimit nearPhysicalMenu 32 neighborAccounts neighborSlopes [] neighborColumn≤17610234 := by
  have combined : nearMeasuredAt neighborAccounts nearFloorList=true := (connectNeighborInvoicePage 0 proveActualNeighborPacket0 (connectNeighborInvoicePage 4 proveActualNeighborPacket1 (connectNeighborInvoicePage 8 proveActualNeighborPacket2 (connectNeighborInvoicePage 12 proveActualNeighborPacket3 (connectNeighborInvoicePage 16 proveActualNeighborPacket4 (connectNeighborInvoicePage 20 proveActualNeighborPacket5 (connectNeighborInvoicePage 24 proveActualNeighborPacket6 (connectNeighborInvoicePage 28 proveActualNeighborPacket7 (by rfl : nearMeasuredAt (neighborAccounts.drop 32) (nearFloorList.drop 32)=true)))))))))
  have paid := nearMeasuredMoney _ _ combined
  have num : nearFloorList.sum=172492 := by decide +kernel
  have line : (neighborSlopes.map ExtraPrice.allowance).sum = -128 := by decide +kernel
  rw [num] at paid
  have chair := trueChairIncome
  unfold nearCashPart at chair
  rw [joinedLimit,noNearJointBill,line]
  omega
end EightActualSquaredCentroidAtlas

open scoped BigOperators
open Finset
namespace EightActualSquaredCentroidAtlas
def nearPrintedBoard (q : Equiv.Perm (Fin 64)) : ℤ :=
  let x (s:Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0) *
    ((x (q i))^2 + (y (q i))^2)) -
    (∑d ∈ Icc 1 32, (d.totient:ℤ)*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2))
theorem nearPrintedIsBoardValue (q : Equiv.Perm (Fin 64)) : nearPrintedBoard q=boardValue q := by
  let X (s:Seat) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let Y (s:Seat) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
  change (∑i : Seat, (∑d ∈ Icc 1 32, if i∈trueGroup d then (d.totient:ℤ)*((trueGroup d).card:ℤ) else 0)*((X (q i))^2+(Y (q i))^2)) -
      (∑d ∈ Icc 1 32,(d.totient:ℤ)*((∑i∈trueGroup d,X (q i))^2+(∑i∈trueGroup d,Y (q i))^2)) = _
  rw [boardValue,allKeys,Finset.sum_product,Fin.sum_univ_two,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have d0 : d≠0 := by have := (Finset.mem_Icc.mp hd).1; omega
  simp only [realFee,squareFee,weight,if_neg d0,Nat.cast_one,one_mul]
  change (d.totient:ℤ)*((∑i∈trueGroup d,X (q i))^2+(∑i∈trueGroup d,Y (q i))^2) =
      (d.totient:ℤ)*(∑i∈trueGroup d,X (q i))^2+(d.totient:ℤ)*(∑i∈trueGroup d,Y (q i))^2
  ring
end EightActualSquaredCentroidAtlas

namespace EightActualSquaredCentroidAtlas
theorem entirePhysicalNeighborHasSmallScore (q : Equiv.Perm Seat) (h : q 59=0) (t : q 29=55) :
    nearPrintedBoard q≤550319 := by
  rw [nearPrintedIsBoardValue]
  have budget := joinedLimitPays nearPhysicalMenu 32 neighborAccounts neighborSlopes [] neighborColumn q
    (placesInNeighbor q h t) noteNeighborOwners
  have bound := budget.trans neighborBillByOriginalPackets
  norm_num only [Nat.cast_ofNat] at bound
  omega
theorem entireRegisteredNeighborLeafOfTheFiledFourGeometryReduction (q : Equiv.Perm Seat)
    (h : q 59=0) (t : q 29=55) (_ : q 47=7 ∨ q 47=56 ∨ q 47=63) : nearPrintedBoard q≤550468 :=
  (entirePhysicalNeighborHasSmallScore q h t).trans (by decide)
end EightActualSquaredCentroidAtlas

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 :=
  EightActualSquaredCentroidAtlas.entireRegisteredNeighborLeafOfTheFiledFourGeometryReduction
