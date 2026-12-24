import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
open scoped BigOperators
open Finset
/- Complete H2 of the reversed third seven-grid branch. Any legal board scoring above 57,192 would force tile 44 onto ten squares by the first price chart. The printed exclusions remove squares 1 and 28; the other eight squares are covered by four terminal charts on disjoint groups. Every fee applies to the actual numbered tiles and their divisor moments. Credits for the upstream reductions: thehalvo, sbkoth and meishijin10086. -/

namespace G7R
def r0 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r1 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]
def r2 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000]
def r3 : Array ℤ := #[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]
def r4 : Array ℤ := #[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]
def r5 : Array ℤ := #[740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]
def r6 : Array ℤ := #[813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680]
def r7 : Array ℤ := #[672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120]
def r8 : Array ℤ := #[813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000]
def r10 : Array ℤ := #[706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240]
def r14 : Array ℤ := #[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]
def r15 : Array ℤ := #[0,0,840000,0,840000,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,0,840000,0,0,0,0,0,0,840000,0,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r16 : Array ℤ := #[0,0,11550,7622,12312,0,0,0,6076,15986,25249,15982,7272,73203,11567,16156,50374,76245,50035,16372,15672,7927,24835,76414,102285,76075,25540,8953,11567,16437,50374,76245,50035,16653,15953,0,7577,16827,25187,16823,6573,0,0,0,16681,7638,17708,0,0]
def r17 : Array ℤ := #[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]
def r18 : Array ℤ := #[0,0,6449,1,5041,0,0,0,15091,16275,17978,6191,1,73492,6161,16140,43772,67123,42764,11621,18481,1,17259,63736,87087,63397,20422,15402,3991,6341,35176,58527,34837,9015,20915,0,1,4149,9989,4145,1455,0,0,0,11563,0,12590,0,0]
def r19 : Array ℤ := #[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]
def r20 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,6720,1680,0,0,0]
def r21 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,15120,0,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r22 : Array ℤ := #[0,0,0,2520,6928,0,0,0,0,0,0,8608,1888,0,4387,0,0,0,0,0,0,(-451),0,0,0,0,0,0,3325,7532,0,0,0,7546,0,0,(-1083),7532,0,7990,(-2534),0,0,0,0,208,0,0,0]
def r23 : Array ℤ := #[0,0,0,2520,6185,0,0,0,0,0,0,8311,1145,0,10016,0,0,0,0,0,0,2456,0,0,0,0,0,0,26568,9794,0,0,0,9132,0,0,1082,10500,0,10169,(-573),0,0,0,0,3125,0,0,0]
def r24 : Array ℤ := #[0,0,0,2520,6460,0,0,0,0,0,0,10527,1420,0,10026,0,0,0,0,0,0,5226,0,0,0,0,0,0,9843,13142,0,0,0,12762,0,0,4125,13728,0,13240,3160,0,0,0,0,6296,0,0,0]
def r25 : Array ℤ := #[0,0,0,2520,11088,0,0,0,0,0,0,9408,3024,0,4956,0,0,0,0,0,0,(-185),0,0,0,0,0,0,4351,8719,0,0,0,8602,0,0,319,8098,0,9106,(-1478),0,0,0,0,1982,0,0,0]
def r27 : Array ℤ := #[0,840000,840000,840000,840000,0,0]
def r31 : Array ℤ := #[0,0,840000,0,840000,0,840000]
def r32 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4235,0,0,0,0,0,0,3395,0,0,0,0,0,0,0,0,0,(-3159),(-1305),(-139),0,0]
def r33 : Array ℤ := #[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]
def r34 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,2696,0,0,0,0,0,0,0,0,0,0,(-1907),(-1168),0,0]
def r38 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2340,5700,2340,0,0]
def r39 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5216,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6812,3452,0,0]
def r41 : Array ℤ := #[0,(-281),(-562),(-843),(-1124),(-1405),(-1685)]
end G7R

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
def totalRent (book : Book) (i s : Cell) : ℤ :=
  ∑ d∈Icc 1 24,(cellFee book d false i s+cellFee book d true i s)
def totalFloor (book : Book) : ℤ :=
  ∑ d∈Icc 1 24,(floorFee book d false+floorFee book d true)
theorem allBills (sc : ℕ) (avail : Seats) (book : Book) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈avail i) (safe : ∀d∈Icc 1 24,∀ a,safeEntry sc avail d a (book d a)=true) :
    totalFloor book ≤ (∑i : Cell,totalRent book i (q i))+(sc:ℤ)*∑ d∈Icc 1 24,trueCost q d := by
  have one (d : ℕ) (hd : d∈Icc 1 24) : floorFee book d false+floorFee book d true ≤
      (∑ i : Cell,(cellFee book d false i (q i)+cellFee book d true i (q i)))+
      (sc:ℤ)*trueCost q d := by
    have h := add_le_add (singleSafe sc avail book d false q fit (safe d hd false))
      (singleSafe sc avail book d true q fit (safe d hd true))
    rw [←trueCostIsBothAxes,Finset.sum_add_distrib,mul_add]
    linarith
  unfold totalFloor totalRent
  calc
    _ ≤ ∑ d∈Icc 1 24,((∑ i : Cell,(cellFee book d false i (q i)+cellFee book d true i (q i)))+
      (sc:ℤ)*trueCost q d) := Finset.sum_le_sum one
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
theorem trueBoardUpper (sc : ℕ) (avail : Seats) (book : Book) (row col : Cell → ℤ) (bound : ℤ)
    (safe : ∀ d ∈ Icc 1 24,∀ a,safeEntry sc avail d a (book d a)=true)
    (point : ∀i,∀s∈avail i,(sc:ℤ)*value W i.val*r s.val+totalRent book i s ≤ row i+col s)
    (number : (∑i,row i)+(∑s,col s)-totalFloor book < (sc:ℤ)*(bound+1)) (pos : 0<(sc:ℤ))
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈avail i) : trueScore q ≤ bound := by
  have A := allBills sc avail book q fit safe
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
structure SeatRule where
  label : Cell
  seat : Cell
  must : Bool
def livesIn (q : Equiv.Perm Cell) (v : SeatRule) : Prop := if v.must then q v.label=v.seat else q v.label≠v.seat
def permits (v : SeatRule) (i s : Cell) : Bool := if i=v.label then if v.must then decide (s=v.seat) else decide (s≠v.seat) else if v.must then decide (s≠v.seat) else true
theorem permitted (q : Equiv.Perm Cell) (v : SeatRule) (ok : livesIn q v) (i : Cell) : permits v i (q i)=true := by
  rcases v with ⟨j,s,b⟩
  cases b <;> by_cases e : i=j
  · subst i; simpa [permits,livesIn] using ok
  · simp [permits,e]
  · subst i; simpa [permits,livesIn] using ok
  · have eq : q j=s := by simpa [livesIn] using ok
    have ne : q i≠s := fun H => e (q.injective (H.trans eq.symm))
    simp [permits,e,ne]
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
theorem admittedByRealRules (rules : List SeatRule) (M : Seats)
    (test : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s =>
      !(rules).all (fun v => permits v i s) || decide (s ∈ M i)))=true)
    (q : Equiv.Perm Cell) (ok : ∀v∈rules,livesIn q v) (i : Cell) : q i∈M i := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp test i (List.mem_finRange i)) (q i) (List.mem_finRange (q i))
  have b : (rules).all (fun v => permits v i (q i))=true :=
    List.all_eq_true.mpr (fun v hv => permitted q v (ok v hv) i)
  simpa only [b,Bool.not_true,Bool.false_or,decide_eq_true_eq] using a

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

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
/-- Each complete tuple is visited once. No two actual tiles share a chair.
Any one of the recorded individual rebates must be met by the true group. -/
def jointMaxCheck (M : Seats) (fee credit : Cell → Cell → ℤ) (p cut : ℤ) :
    List Cell → List Cell → ℤ → ℤ → ℤ → ℤ → Bool
  | [],_,x,y,c,best => decide (cut+best ≤ c+p*(x^2+y^2))
  | i::js,occupied,x,y,c,best => (M i).all fun s =>
    decide (s∈occupied) ||
      jointMaxCheck M fee credit p cut js (s::occupied)
        (x+takeComponent false s) (y+takeComponent true s) (c+fee i s)
        (max best (credit i s))

theorem allCreditsOnActualPath (M : Seats) (fee credit : Cell → Cell → ℤ) (p cut : ℤ)
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (js occupied : List Cell) (x y c best wanted : ℤ) (unique : js.Nodup)
    (available : ∀j∈js,q j∉occupied)
    (supports : wanted≤best ∨ ∃j∈js,wanted≤credit j (q j))
    (ok : jointMaxCheck M fee credit p cut js occupied x y c best=true) :
    cut+wanted ≤ c+(js.map (fun i => fee i (q i))).sum+
      p*((x+(js.map (fun i => takeComponent false (q i))).sum)^2+
         (y+(js.map (fun i => takeComponent true (q i))).sum)^2) := by
  induction js generalizing occupied x y c best with
  | nil =>
    have w : wanted≤best := by simpa using supports
    have chk : cut+best≤c+p*(x^2+y^2) := of_decide_eq_true ok
    simp only [List.map_nil,List.sum_nil,add_zero]
    linarith
  | cons i js ih =>
    have step := List.all_eq_true.mp ok (q i) (fit i)
    have fresh : q i∉occupied := available i (by simp)
    simp only [decide_eq_false fresh,Bool.false_or] at step
    have nd := List.nodup_cons.mp unique
    have remain : ∀j∈js,q j∉q i::occupied := by
      intro j hj hq
      rcases List.mem_cons.mp hq with e|e
      · exact nd.1 (q.injective e ▸ hj)
      · exact available j (by simp [hj]) e
    have bound : wanted ≤ max best (credit i (q i)) ∨ ∃j∈js,wanted≤credit j (q j) := by
      rcases supports with hu|⟨j,hj,hv⟩
      · exact Or.inl (le_trans hu (le_max_left _ _))
      · rcases List.mem_cons.mp hj with eq|other
        · subst j; exact Or.inl (le_trans hv (le_max_right _ _))
        · exact Or.inr ⟨j,other,hv⟩
    have g := ih (q i::occupied) (x+takeComponent false (q i))
      (y+takeComponent true (q i)) (c+fee i (q i)) (max best (credit i (q i)))
      nd.2 remain bound step
    simpa only [List.map_cons,List.sum_cons,add_assoc] using g

theorem singleDivisorAllSelectedSeatRebates (sc d : ℕ) (avail : Seats) (book : Book) (joint : JointBook)
    (g : JointOffer) (hg : joint d=some g) (credit : Cell → Cell → ℤ)
    (h : jointMaxCheck avail g.rent credit ((sc:ℤ)*(d.totient:ℤ)) g.reserve
      (listedCells d) [] 0 0 0 0=true) (q : Equiv.Perm Cell) (fit : ∀j,q j∈avail j)
    (wanted : ℤ) (matchOne : wanted≤0 ∨ ∃j∈listedCells d,wanted≤credit j (q j)) :
    mixedFloor book joint d+wanted ≤ (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
  have nd : (listedCells d).Nodup := (List.nodup_finRange _).filter _
  have g₁ := allCreditsOnActualPath avail g.rent credit ((sc:ℤ)*(d.totient:ℤ)) g.reserve
    q fit (listedCells d) [] 0 0 0 0 wanted nd (by simp) matchOne h
  simp only [listFinsetSum,zero_add] at g₁
  simpa only [mixedFloor,mixedRent,hg,Finset.sum_ite_mem,Finset.univ_inter,
    trueCost,takeComponent,component,Bool.false_eq_true,if_false,if_true,
    SevenNearOriginalMessages.x,SevenNearOriginalMessages.y,mul_assoc] using g₁
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
/-- Reduce the physical rent paid on at most one label. Anyone actually using
that label and chair must fund the additional amount in this same divisor. -/
def billLessOne (fee : Cell → Cell → ℤ) (i : Cell) (repay : Cell → ℤ) (j s : Cell) : ℤ :=
  fee j s - (if j=i then repay s else 0)

theorem oneLocalJointRebate (sc d : ℕ) (avail : Seats) (book : Book) (joint : JointBook)
    (g : JointOffer) (hg : joint d=some g) (i : Cell) (hi : i∈st d) (repay : Cell → ℤ)
    (paid : jointCheck avail (billLessOne g.rent i repay) ((sc:ℤ)*(d.totient:ℤ)) g.reserve
      (listedCells d) [] 0 0 0=true) (q : Equiv.Perm Cell) (fit : ∀j,q j∈avail j) :
    mixedFloor book joint d+repay (q i) ≤ (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
  have H := trueJointDivisor sc d avail (billLessOne g.rent i repay) g.reserve q fit paid
  have pay : (∑j∈st d, (if j=i then repay (q j) else 0))=repay (q i) := by simp [hi]
  simp only [billLessOne, Finset.sum_sub_distrib, pay] at H
  simp only [mixedFloor,mixedRent,hg, Finset.sum_ite_mem, Finset.univ_inter]
  linarith

theorem everySeatPaysOneDivisorAndItsActualMatchingSlack (sc : ℕ) (avail : Seats) (book : Book) (joint : JointBook)
    (row col : Cell → ℤ) (bound : ℤ)
    (safe : ∀ d ∈ Icc 1 24,genuineDivisorStatement sc avail book joint d)
    (point : ∀i,∀s∈avail i,(sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ row i+col s)
    (pos : 0<(sc:ℤ)) (q : Equiv.Perm Cell) (fit : ∀ i,q i∈avail i) (above : bound < trueScore q) (i : Cell)
    (d₀ : ℕ) (hd₀ : d₀ ∈ Icc 1 24) (rebate : ℤ)
    (special : mixedFloor book joint d₀+rebate ≤
      (∑j,mixedRent book joint d₀ j (q j))+(sc:ℤ)*trueCost q d₀) :
    rebate + row i + col (q i) - ((sc:ℤ)*value W i.val*r (q i).val+mixedTotalRent book joint i (q i))
    ≤ (∑j,row j)+(∑s,col s)-mixedTotalFloor book joint-(sc:ℤ)*(bound+1) := by
  let earnings : Cell → ℤ := fun j => (sc:ℤ)*value W j.val*r (q j).val+mixedTotalRent book joint j (q j)
  let row2 : Cell → ℤ := fun j => if j=i then earnings i-col (q i) else row j
  have P : ∀ j,earnings j ≤ row2 j+col (q j) := by
    intro j
    by_cases h : j=i
    · subst j
      simp [row2]
    · simpa [row2,h,earnings] using point j (q j) (fit j)
  have A : mixedTotalFloor book joint+rebate ≤ (∑j,mixedTotalRent book joint j (q j))+
      (sc:ℤ)*∑d∈Icc 1 24,trueCost q d := by
    have H (d : ℕ) (hd : d∈Icc 1 24) :
        mixedFloor book joint d+(if d=d₀ then rebate else 0) ≤
          (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
      by_cases eq : d=d₀
      · subst d; simpa using special
      · simpa [eq] using safe d hd q fit
    have S := Finset.sum_le_sum H
    have e : (∑d∈Icc 1 24,(if d=d₀ then rebate else 0))=rebate := by simp [hd₀]
    simp only [Finset.sum_add_distrib,e,← Finset.mul_sum] at S
    unfold mixedTotalFloor mixedTotalRent
    calc
      _ ≤ _ := S
      _ = _ := by congr 1; exact Finset.sum_comm
  have B := Finset.sum_le_sum (s:=univ) (fun j _ => P j)
  have C : (∑j,col (q j))=∑j,col j := Equiv.sum_comp q col
  have S2 : (∑j,row2 j)=(∑j,row j)+(earnings i-col (q i)-row i) := by
    have pt (j : Cell) : row2 j=row j+(if j=i then earnings i-col (q i)-row i else 0) := by
      by_cases h : j=i
      · subst j
        simp [row2]
      · simp [row2,h]
    simp_rw [pt]
    simp [Finset.sum_add_distrib]
  simp only [earnings,Finset.sum_add_distrib,C,S2] at B
  have R : (∑j : Cell,(sc:ℤ)*value W j.val*r (q j).val)=(sc:ℤ)*gross q := by
    simp only [gross,Finset.mul_sum,mul_assoc]
  rw [R] at B
  have bound' : bound+1≤trueScore q := by omega
  have best := mul_le_mul_of_nonneg_left bound' pos.le
  unfold trueScore at best
  rw [mul_sub] at best
  linarith
end GridPrices

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
abbrev Credits := ℕ → Cell → Cell → ℤ
def actualPaidCredit (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (book : Book) (joint : JointBook) (cr : Credits) (d : ℕ) : Bool :=
  match joint d with
  | none => compressedMixedBill sc p M book joint d
  | some g => jointMaxCheck M g.rent (cr d) ((sc:ℤ)*(d.totient:ℤ)) g.reserve (listedCells d) [] 0 0 0 0
def claimOneCredit (joint : JointBook) (cr : Credits) (d : ℕ) (i s : Cell) :=
  match joint d with
  | none => (0:ℤ)
  | some _ => if i∈listedCells d then cr d i s else 0
theorem physicalLedger (sc : ℕ) (p : ProjectionMenu) (M : Seats) (book : Book) (joint : JointBook)
    (cr : Credits) (d : ℕ) (project : ∀ a i s,s∈M i → component a s∈p a i)
    (paid : actualPaidCredit sc p M book joint cr d=true) (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (wanted : ℤ) (whenNone : joint d=none → wanted≤0)
    (occurs : wanted≤0 ∨ ∃i∈listedCells d,wanted≤cr d i (q i)) :
    mixedFloor book joint d+wanted ≤ (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
  cases h : joint d with
  | none =>
    have ok : compressedMixedBill sc p M book joint d=true := by simpa only [actualPaidCredit,h] using paid
    have H := singleMixed sc M book joint d q fit (compactMixedSound sc p M book joint d project ok)
    have z := whenNone h
    linarith
  | some g =>
    apply singleDivisorAllSelectedSeatRebates sc d M book joint g h (cr d) _ q fit wanted occurs
    simpa only [actualPaidCredit,h] using paid
theorem highBoardFitsNextActualMenu (sc : ℕ) (p : ProjectionMenu) (M next : Seats)
    (book : Book) (joint : JointBook) (cr : Credits) (row col : Cell → ℤ) (id : Cell → Cell → ℕ)
    (target room : ℤ) (project : ∀ a i s,s∈M i → component a s∈p a i)
    (paid : ∀ d ∈ Icc 1 24,actualPaidCredit sc p M book joint cr d=true)
    (funded : ∀i,∀s∈M i,(sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s≤row i+col s)
    (roomEq : (∑j,row j)+(∑s,col s)-mixedTotalFloor book joint-(sc:ℤ)*(target+1)=room)
    (gates : ∀i,∀s∈M i,s∉next i → id i s∈Icc 1 24 ∧
       room < claimOneCredit joint cr (id i s) i s+row i+col s-
         ((sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
    (pos : 0<(sc:ℤ)) (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (big : target<trueScore q) (i : Cell) : q i∈next i := by
  by_contra miss
  let d := id i (q i)
  let want := claimOneCredit joint cr d i (q i)
  have e := gates i (q i) (fit i) miss
  have hd : d∈Icc 1 24 := e.1
  have safe : ∀ n∈Icc 1 24,genuineDivisorStatement sc M book joint n := by
    intro n hn v hv
    simpa only [add_zero] using physicalLedger sc p M book joint cr n project (paid n hn) v hv 0
      (fun _ => le_rfl) (Or.inl le_rfl)
  have wnone : joint d=none → want≤0 := by intro h; simp [want,claimOneCredit,h]
  have wocc : want≤0 ∨ ∃k∈listedCells d,want≤cr d k (q k) := by
    cases h : joint d with
    | none => exact Or.inl (wnone h)
    | some g =>
      by_cases mem : i∈listedCells d
      · exact Or.inr ⟨i,mem,by simp [want,claimOneCredit,h,mem]⟩
      · exact Or.inl (by simp [want,claimOneCredit,h,mem])
  have spec := physicalLedger sc p M book joint cr d project (paid d hd) q fit want wnone wocc
  have small := everySeatPaysOneDivisorAndItsActualMatchingSlack sc M book joint row col target
    safe funded pos q fit big i d hd want spec
  rw [roomEq] at small
  exact (not_lt_of_ge small) e.2
end GridPrices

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
namespace ActualWholeThirdDirectGroup0First
def permittedChairs : Array (List Cell) := #[[1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46],[43],[35],[41],[4,12,13,20],[48],[5],[6],[7],[42],[47],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,6,0,0,0,0,0,7,0,0,0,8,0,9,0,0,10,0,0,11,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[6],[5],[0,1,2],[0],[1],[4,5,6]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,2,3,0,0,1,0,0,0,0,0,4,0,0,0,0,0,4,0,0,0,5,0,1,0,0,1,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,4,0,1,6,0,0,1,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,4,0,4,0,0,2,0,0,4,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 169*((u:ℤ)-3),fun k u => 0+(-169)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,1123,842,3642,1124,1964,16746],#[0,1176,842,284,1124,1126,1966],#[0,0,0,0,0,0,0],#[0,840,281,1121,1124,1964,1405],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,840,842,1682,1124,1964,1966],#[0,840,281,1121,1124,1964,1405],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,840,842,1682,1124,1964,1966],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[4776],#[4776,3936,3934,3094,3652,2812,2810],#[4776,4774,3934,4492,3652,3650,2810,3368,2528,2526,1686,2244,1404],#[6742,6740,5900,5898,5058,5616,4776,4774,3934,4492,3652,3650,2810,3368,2528,2526,1686,2244,1404],#[35577,26337,18777,12897,8697,6177,5337,5335,4495,4493,3653,4211,3371,3369,2529,3087,2247,2245,1405,1963,1123,1121,281,840,0],#[106977,89337,73377,59097,46497,35577,26337,18777,12897,8697,6177,5337,5335,4495,4493,3653,4211,3371,3369,2529,3087,2247,2245,1405,1963,1123,1121,281,840,0,840],#[248097,220377,194337,169977,147297,126297,106977,89337,73377,59097,46497,35577,26337,18777,12897,8697,6177,5337,5335,4495,4493,3653,4211,3371,3369,2529,3087,2247,2245,1405,1963,1123,1121,281,840,0,840],#[447731,409931,373811,339371,306611,275531,246131,218411,192371,168011,145331,124331,105011,87371,71411,57131,44531,33611,24371,16811,10931,6731,4211,3371,3369,2529,3087,2247,2245,1405,1963,1123,1121,281,840,0,840,3360,7560,13440,21000,30240,41160],#[708406,660526,614326,569806,526966,485806,446326,408526,372406,337966,305206,274126,244726,217006,190966,166606,143926,122926,103606,85966,70006,55726,43126,32206,22966,15406,9526,5326,2806,1966,1964,1124,1682,842,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[708406,660526,614326,569806,526966,485806,446326,408526,372406,337966,305206,274126,244726,217006,190966,166606,143926,122926,103606,85966,70006,55726,43126,32206,22966,15406,9526,5326,2806,1966,1964,1124,1682,842,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[757966,708406,660526,614326,569806,526966,485806,446326,408526,372406,337966,305206,274126,244726,217006,190966,166606,143926,122926,103606,85966,70006,55726,43126,32206,22966,15406,9526,5326,2806,1966,1964,1124,1682,842,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,(-281),(-562),(-843),(-227),613,14085],#[0,(-281),(-297),(-843),(-1124),(-1405),(-1685)],#[0,0,0,0,0,0,0],G7R.r41,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r41,G7R.r41,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r41,#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-4777)],#[(-4777),(-4496),(-4215),(-3934),(-3653),(-3372),(-3091)],#[(-4777),(-4496),(-4215),(-3934),(-3653),(-3372),(-3091),(-2810),(-2529),(-2248),(-1967),(-1686),(-1405)],#[(-5058),(-4777),(-4496),(-4215),(-3934),(-3653),(-3372),(-3091),(-2810),(-2529),(-2248),(-1967),(-1686),(-1405),(-1124),(-843),(-562),(-281),0],#[(-5055),(-4775),(-4495),(-4215),(-3934),(-3653),(-3372),(-3091),(-2810),(-2529),(-2248),(-1967),(-1686),(-1405),(-1124),(-843),(-562),(-281),0,840,3360,7560,13440,21000,30240],#[25185,15945,8385,2505,(-1695),(-4215),(-5055),(-4775),(-4495),(-4215),(-3934),(-3653),(-3372),(-3091),(-2810),(-2529),(-2248),(-1967),(-1686),(-1405),(-1124),(-843),(-562),(-281),0,840,3360,7560,13440,21000,30240],#[115905,96585,78945,62985,48705,36105,25185,15945,8385,2505,(-1695),(-4215),(-5055),(-4775),(-4495),(-4215),(-3934),(-3653),(-3372),(-3091),(-2810),(-2529),(-2248),(-1967),(-1686),(-1405),(-1124),(-843),(-562),(-281),0,840,3360,7560,13440,21000,30240],#[268790,239390,211670,185630,161270,138590,117590,98270,80630,64670,50390,37790,26870,17630,10070,4190,(-10),(-2530),(-3370),(-3090),(-2810),(-2529),(-2248),(-1967),(-1686),(-1405),(-1124),(-843),(-562),(-281),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[482155,442675,404875,368755,334315,301555,270475,241075,213355,187315,162955,140275,119275,99955,82315,66355,52075,39475,28555,19315,11755,5875,1675,(-845),(-1685),(-1405),(-1124),(-843),(-562),(-281),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[754315,704755,656875,610675,566155,523315,482155,442675,404875,368755,334315,301555,270475,241075,213355,187315,162955,140275,119275,99955,82315,66355,52075,39475,28555,19315,11755,5875,1675,(-845),(-1685),(-1405),(-1124),(-843),(-562),(-281),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[754315,704755,656875,610675,566155,523315,482155,442675,404875,368755,334315,301555,270475,241075,213355,187315,162955,140275,119275,99955,82315,66355,52075,39475,28555,19315,11755,5875,1675,(-845),(-1685),(-1405),(-1124),(-843),(-562),(-281),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,(-1680),(-62),(-1742),(-62),(-1742),35309],#[0,1680,0,1618,(-62),1557,(-123)],#[0,1618,(-62),1618,(-62),1557,(-123)],#[0,0,0,0,0,0,0],#[0,(-1680),(-62),(-1742),(-62),(-1742),35309],#[0,0,0,0,0,0,0],#[0,3095,220,1618,(-62),1557,(-123)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-1990)],#[(-1989),(-309),(-1928),(-248),(-1927),(-247),(-1866)],#[(-1988),(-308),(-1927),(-247),(-1927),(-247),(-1866),(-186),(-1804),(-124),(-1804),(-124),(-1742)],#[25015,13255,4855,(-185),(-1865),(-185),(-1865),(-185),(-1804),(-124),(-1742),(-62),(-1742),(-62),(-1680),0,1680,6720,15120],#[134215,105655,80455,58615,40135,25015,13255,4855,(-185),(-1865),(-185),(-1865),(-185),(-1804),(-124),(-1742),(-62),(-1742),(-62),(-1680),0,1680,6720,15120,26880],#[329157,283797,241797,203157,167877,135957,107397,82197,60357,41877,26757,14997,6597,1557,(-123),1557,(-62),1618,220,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[329157,283797,241797,203157,167877,135957,107397,82197,60357,41877,26757,14997,6597,1557,(-123),1557,(-62),1618,220,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,(-806),1373,(-115),1382,576,38759],#[0,1497,691,2188,1382,2879,2073],#[0,1497,691,2188,1382,2879,2073],#[0,0,0,0,0,0,0],#[0,(-806),1373,(-115),1382,576,38759],#[0,0,0,0,0,0,0],#[0,5318,691,2188,1382,6372,2216],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[2649],#[2649,3455,1958,2764,1267,2073,576],#[2649,3455,1958,2764,1267,2073,576,1382,(-115),691,(-806),0,1680],#[2792,3598,1958,2764,1267,2073,576,1382,(-115),691,(-806),0,1680,6720,15120,26880,42000,60480,82320],#[63272,44792,29672,17912,9512,4472,2792,3598,1958,2764,1267,2073,576,1382,(-115),691,(-806),0,1680,6720,15120,26880,42000,60480,82320],#[205496,170216,138296,109736,84536,62696,44216,29096,17336,8936,3896,2216,3062,1382,2188,691,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920],#[432296,380216,331496,286136,244136,205496,170216,138296,109736,84536,62696,44216,29096,17336,8936,3896,2216,3062,1382,2188,691,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Bonuses : Array (Array ℤ) := #[#[0,0,9318,3710,0,0,0,0,18964,33915,41498,23831,0,44092,26135,42484,81743,105933,71324,22540,0,29215,57884,114503,138693,104084,38428,2,32855,49486,88463,112653,78044,29542,7001,0,33905,48195,54876,38111,12742,0,0,0,34610,23887,25556,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6Credit (i v : Cell) : ℤ := ((g6Bonuses[(i.val+1)/6-1]?.getD #[])[v.val]?).getD 0
def g6Rent : Array (Array ℤ) := #[#[0,0,16878,17150,17640,0,0,0,19804,42315,55778,42311,21000,65932,16895,42484,89303,119373,88964,42700,21000,17455,55364,119543,149613,119204,56068,18482,16895,42766,89303,119373,88964,42982,21281,0,21305,43155,55716,43151,20302,0,0,0,22010,17167,23036,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,21840⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,280,559,839,840,1120,25571],#[0,280,559,561,840,1120,1400],#[0,2,281,0,0,0,0],#[0,280,559,839,840,1120,1400],#[0,280,559,839,840,1120,1400],#[0,0,0,0,0,0,0],#[0,280,559,839,840,1120,25571]]
def a7v0Reserve : Array (Array ℤ) := #[#[3081],#[3081,2801,2522,2243,2241,1961,1682],#[3081,2801,2522,2520,2241,1961,1682,1680,1401,1121,842,840,561],#[3360,3080,2800,2520,2519,2239,1960,1680,1679,1399,1120,840,839,559,280,0,2520,10080,22680],#[42840,25200,12600,5040,2520,2240,1960,1680,1679,1399,1120,840,839,559,280,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[229691,186851,149051,116291,88571,64120,41440,23800,11200,3640,1120,840,839,559,280,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[592571,519491,451451,388451,330491,277571,229691,186851,149051,116291,88571,64120,41440,23800,11200,3640,1120,840,839,559,280,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,205,484,615,819,1099,27170],#[0,205,410,615,819,1024,1229],#[0,0,0,0,0,205,410],#[0,205,410,615,819,1024,1229],#[0,205,410,615,819,1024,1229],#[0,0,0,0,0,0,0],#[0,205,484,615,819,1099,27170]]
def a7v1Reserve : Array (Array ℤ) := #[#[3481],#[3481,3276,3072,2867,2662,2457,2253],#[3482,3277,3072,2867,2662,2457,2253,2048,1843,1638,1434,1229,1024],#[43877,26237,13637,6077,3557,3277,3072,2867,2662,2457,2253,2048,1843,1638,1434,1229,1024,819,615],#[232519,189679,151879,119119,91399,65328,42648,25008,12408,4848,2328,2048,1843,1638,1434,1229,1024,819,615,410,205,0,2520,10080,22680],#[594170,521090,453050,390050,332090,279170,231290,188450,150650,117890,90170,64099,41419,23779,11179,3619,1099,819,615,484,205,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[594170,521090,453050,390050,332090,279170,231290,188450,150650,117890,90170,64099,41419,23779,11179,3619,1099,819,615,484,205,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1119,(-561),558,(-842),471,(-1209)],#[0,1313,(-87),1032,(-648),471,(-1209)],#[0,0,0,0,0,0,0],#[0,1313,(-87),1032,(-648),471,(-1209)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-738)],#[(-738),(-1857),(-177),(-1296),104,(-1209),471],#[40791,25671,13911,5511,471,(-1209),471,(-648),1032,(-87),1313,0,1680],#[202071,166791,134871,106311,81111,59271,40791,25671,13911,5511,471,(-1209),471,(-648),1032,(-87),1313,0,1680],#[485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320],G7R.r19,G7R.r17]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,1346,901,1148,2828,4343,3729],#[0,247,901,2581,2828,4343,3729],#[0,0,0,0,0,0,0],#[0,(-615),901,2581,2828,3481,3729],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[7457],#[7458,7210,6557,6309,4630,3114,3728],#[64209,45729,30609,18849,10449,5409,3729,3481,2828,2581,901,(-615),0],#[245649,207009,171729,139809,111249,86049,64209,45729,30609,18849,10449,5409,3729,3481,2828,2581,901,(-615),0],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],G7R.r19,G7R.r17]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g9Bonuses : Array (Array ℤ) := #[G7R.r18,G7R.r0,G7R.r18,G7R.r0,G7R.r0]
def g9Credit (i v : Cell) : ℤ := ((g9Bonuses[(i.val+1)/9-1]?.getD #[])[v.val]?).getD 0
def g9Rent : Array (Array ℤ) := #[G7R.r16,G7R.r0,G7R.r16,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,17718⟩
def g10Bonuses : Array (Array ℤ) := #[#[0,0,55225,60889,69075,0,0,0,38695,68902,87757,81986,66067,118694,21994,52975,107490,142952,120238,79367,65363,10856,54157,126031,161494,138780,81037,51146,1896,33158,87391,122854,100140,59550,45546,0,0,29545,47498,42629,25172,0,0,0,0,549,14114,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10Credit (i v : Cell) : ℤ := ((g10Bonuses[(i.val+1)/10-1]?.getD #[])[v.val]?).getD 0
def g10Rent : Array (Array ℤ) := #[#[0,0,53545,54169,53955,0,0,0,57175,85702,99517,85346,57667,95174,53914,86575,139410,169832,138718,86087,56963,54536,99517,169711,200134,169020,99517,54506,53976,86918,139471,169894,138780,86430,57306,0,58800,86665,99578,86309,57092,0,0,0,58800,54309,59474,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,60480⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,(-831),(-132),(-693),149,(-764),27888],#[0,780,(-132),710,149,848,17],#[0,2786,149,710,149,2390,17],#[0,842,281,980,149,929,287]]
def a11v0Reserve : Array (Array ℤ) := #[#[33],#[34,865,166,727,(-115),797,17],#[304,946,166,997,298,859,17,929,149,710,149,842,0],#[151487,105287,67487,38087,17087,4487,287,929,149,980,281,842,0,4200,16800,37800,67200,105000,151200],G7R.r14]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-140),559,622,894,754,31026],#[0,272,132,622,894,1166,1026],#[0,272,132,404,894,1166,1026],#[0,272,762,1034,894,1166,1656]]
def a11v1Reserve : Array (Array ℤ) := #[#[2052],#[2052,2192,1702,1430,1158,1298,808],#[2682,2192,1920,2060,1570,1298,1026,1166,676,404,132,272,0],#[152856,106656,68856,39456,18456,5856,1656,1166,894,1034,762,272,0,4200,16800,37800,67200,105000,151200],G7R.r14]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12Credit (i v : Cell) : ℤ := ((g12Bonuses[(i.val+1)/12-1]?.getD #[])[v.val]?).getD 0
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,(-370),1825,203,1825,(-432),36619],#[0,(-1399),4683,203,4683,(-1605),17],#[0,1622,3671,2196,3671,1416,17]]
def a13v0Reserve : Array (Array ℤ) := #[#[220],#[220,591,(-1382),17,(-1605),797,203],#[45377,20177,5057,17,1416,3671,2196,3671,1622,0,5040,20160,45360],G7R.r33]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,(-920),1326,406,1326,462,38645],#[0,(-920),5005,406,6105,462,2043],#[0,1598,3654,2246,4416,2302,1382]]
def a13v1Reserve : Array (Array ℤ) := #[#[1788],#[1788,2708,462,1382,462,1326,406],#[46742,21542,6422,1382,2302,4416,2246,3654,1598,0,5040,20160,45360],G7R.r33]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Bonuses : Array (Array ℤ) := #[#[0,0,0,2757,691,0,0,0,18084,48119,64067,48044,16688,37651,17304,55457,109800,142356,109391,45669,0,25422,75895,147599,180154,142366,61555,0,27102,65537,119599,152154,109326,45669,0,0,41278,70652,80874,55674,15149,0,0,0,41667,29446,22680,0,0],#[0,0,0,13117,1253,0,0,0,36841,97397,123705,97884,36289,7695,18285,107119,191983,234899,189405,95507,282,40405,141559,243784,283970,231126,120356,9244,37882,126998,208850,241686,188843,95226,0,0,73968,123783,139110,104111,33627,0,0,0,39356,37279,20714,0,0],G7R.r0]
def g14Credit (i v : Cell) : ℤ := ((g14Bonuses[(i.val+1)/14-1]?.getD #[])[v.val]?).getD 0
def g14Rent : Array (Array ℤ) := #[#[0,0,7560,12837,8251,0,0,0,20322,57917,76385,57842,21376,41072,7089,57842,119745,154821,119336,57917,10981,12687,75760,155024,190099,154614,76323,13501,6807,57842,119464,154539,119054,57917,10981,0,20983,57917,75482,57842,19837,0,0,0,11292,11454,12248,0,0],#[0,0,7560,23197,8813,0,0,0,39361,107477,136305,107964,41539,11116,5685,107119,199543,244979,199695,108317,11263,20245,133999,243784,289220,243936,135686,22745,5122,106838,198980,244416,199133,108036,10981,0,38898,106353,134280,106841,38877,0,0,0,9326,19849,10844,0,0],G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,23581⟩
def g15Bonuses : Array (Array ℤ) := #[#[0,0,52990,83685,106821,0,0,0,36692,102009,145894,155074,144026,191443,0,76172,165797,226290,218527,182526,163312,3920,92411,199397,259890,252127,199254,164154,0,76453,165797,226290,218527,182807,163593,0,38255,102911,145894,155976,143389,0,0,0,58245,83825,112341,0,0],G7R.r0,G7R.r0]
def g15Credit (i v : Cell) : ℤ := ((g15Bonuses[(i.val+1)/15-1]?.getD #[])[v.val]?).getD 0
def g15Rent : Array (Array ℤ) := #[#[0,0,36190,43365,36261,0,0,0,53492,102009,122374,101314,53306,57043,36960,103052,175877,212850,174847,101886,38992,44240,122651,212837,249810,211807,121974,43194,36960,103333,175877,212850,174847,102167,39273,0,55055,102911,122374,102216,52669,0,0,0,41445,43505,41781,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,43680⟩
def g16Bonuses : Array (Array ℤ) := #[#[0,0,50858,43181,23714,0,0,0,76681,107742,113255,79832,23856,22812,48647,108040,174815,198970,148604,67675,0,40529,112240,196376,231937,183605,85804,2243,21486,81160,147654,183215,146288,67675,0,0,24141,65947,83998,64917,14122,0,0,0,0,648,0,0,0],#[0,0,50858,43181,23714,0,0,0,77543,107742,113255,79832,24718,22812,48647,108902,174815,198970,148604,68537,0,40529,113102,196376,231937,183605,86666,2243,21486,82022,147654,183215,146288,68537,0,0,25002,65947,83998,64917,14984,0,0,0,0,648,0,0,0],G7R.r0]
def g16Credit (i v : Cell) : ℤ := ((g16Bonuses[(i.val+1)/16-1]?.getD #[])[v.val]?).getD 0
def g16Rent : Array (Array ℤ) := #[#[0,0,74378,83501,74114,0,0,0,95515,148062,170375,147032,94416,90012,74201,150394,227249,266170,225884,148315,77280,82883,171394,265610,304531,264245,169804,82883,73920,150394,226968,265889,225602,148315,77280,0,96735,148621,170032,147591,93436,0,0,0,79314,83322,79314,0,0],#[0,0,74378,83501,74114,0,0,0,96377,148062,170375,147032,95278,90012,74201,151256,227249,266170,225884,149177,77280,82883,172256,265610,304531,264245,170666,82883,73920,151256,226968,265889,225602,149177,77280,0,97596,148621,170032,147591,94298,0,0,0,79314,83322,79314,0,0],G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,163314⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,65283,42932,66049,0,0,0,25200,0,2508,0,27400,163221,64961,0,3308,22424,2414,0,69189,44552,2447,23115,55333,21733,2447,44552,64680,0,2468,22293,2133,0,69190,0,27400,0,2316,0,21000,0,0,0,69575,42932,57165,0,0],#[0,0,14883,4201,15649,0,0,0,4200,0,2508,0,5180,90601,14561,0,22241,52481,22241,0,18789,4689,2447,52481,82721,51973,2447,5350,14280,0,22241,52481,22241,0,18790,0,4861,0,2508,0,0,0,0,0,19175,4279,16005,0,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,62763,46405,63864,0,0,0,31920,4200,1032,4535,33794,162895,62441,4200,788,14228,788,5094,67563,46202,280,14228,27668,14228,1662,48245,62441,4481,788,14228,788,5375,67845,0,33421,5040,971,5375,33095,0,0,0,67895,46422,69260,0,0],#[0,0,21603,15325,22704,0,0,0,10920,13440,20352,13775,12794,91495,21281,13440,40268,63788,40268,14334,26403,15122,19600,63788,87308,63788,20982,17165,21281,13721,40268,63788,40268,14615,26685,0,12421,14280,20291,14615,12095,0,0,0,26735,15342,28100,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,18815⟩
def g18Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,51730,29492,52831,0,0,0,15120,0,79,0,17320,145581,53231,0,9188,31533,8294,0,53229,31112,1150,31587,68493,30693,489,31112,53229,0,8348,30693,8013,0,53511,0,17320,0,1,0,15120,0,0,0,54984,29492,47925,0,0],#[0,0,7323,1,8089,0,0,0,0,0,5868,0,980,78841,7001,0,32321,61904,32321,0,11229,489,5807,62595,97841,61213,5807,1150,6720,0,32321,61965,32321,0,11230,0,661,0,5868,0,0,0,0,0,11615,79,12645,0,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,50163,35485,51264,0,0,0,22680,0,(-1488),335,24554,145255,49841,0,1628,16748,1628,894,54963,35282,(-2240),16748,31868,16748,(-858),37325,49841,281,1628,16748,1628,1175,55245,0,24181,840,(-1549),1175,23855,0,0,0,55295,35502,56660,0,0],#[0,0,14883,10285,15984,0,0,0,7560,15120,23712,15455,9434,79735,14561,15120,46988,72188,46988,16014,19683,10082,22960,72188,97388,72188,24342,12125,14561,15401,46988,72188,46988,16295,19965,0,9061,15960,23651,16295,8735,0,0,0,20015,10302,21380,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,16295⟩
def g20Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,14913,0,0,0,0,0,0,0,2669,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,24993,15120,0,0,0,0,0,0,2669,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Bonuses : Array (Array ℤ) := #[#[0,0,2030,9426,574,0,0,0,21711,56086,76674,53864,17258,33099,1337,56224,131072,168902,124877,50791,0,10164,77370,169578,220067,163515,72557,5880,924,56092,128282,165742,122915,50940,149,0,17826,53716,73666,48684,6412,0,0,0,4002,6548,0,0,0],#[0,0,3075,17918,4002,0,0,0,41011,106630,134664,106791,39045,4137,149,105717,210148,256778,206508,102464,924,15971,133858,255957,320469,254530,133612,16187,0,105849,206608,255838,204668,102877,1337,0,37910,100880,132600,99276,27044,0,0,0,574,14891,0,0,0]]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[#[0,0,6230,11221,6569,0,0,0,18146,56086,74269,55659,19126,39167,6172,56859,119107,153897,118345,56859,10268,10931,73937,153545,188335,152783,74425,11948,5891,56859,118825,153615,118063,56859,10268,0,19580,56859,74139,56432,18360,0,0,0,11345,11221,11948,0,0],#[0,0,7275,22845,8805,0,0,0,38799,106630,135391,107394,40902,10194,6029,107397,199536,244905,199965,108521,11181,20171,133858,243357,288726,243787,135469,22244,5880,107529,199387,244756,199816,108653,11313,0,39089,106259,134118,107024,38992,0,0,0,10153,20609,11948,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,16148⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,30048,11012,29784,0,0,0,3360,0,79,661,5560,117481,28311,0,20948,56115,21274,0,28029,12632,1150,56787,102093,55893,489,12632,28029,980,21647,55893,19773,0,28311,0,5560,1369,1,0,3360,0,0,0,29784,11012,29445,0,0],#[0,0,603,1,1369,0,0,0,0,8400,20988,8400,980,63721,281,8400,59588,88784,58694,8400,4509,489,20927,89475,136481,88093,20927,1150,0,8400,58748,88845,58413,8400,4510,0,661,8400,20988,8400,0,0,0,0,4895,79,5925,0,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,33363,22045,34464,0,0,0,12600,0,1872,335,14474,118375,33041,0,11708,30188,11708,894,38163,21842,1120,30188,48668,30188,2502,23885,33041,281,11708,30188,11708,1175,38445,0,14101,840,1811,1175,13775,0,0,0,38495,22062,39860,0,0],#[0,0,9843,8605,10944,0,0,0,9240,26880,38832,27215,11114,64615,9521,26880,68828,97388,68828,27774,14643,8402,38080,97388,125948,97388,39462,10445,9521,27161,68828,97388,68828,28055,14925,0,10741,27720,38771,28055,10415,0,0,0,14975,8622,16340,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,19655⟩
def g24Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,none,none,none,none,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,some g9,some g10,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,6,6,1,1,1,1,6,6,6,6,1,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,1,1,1,6,6,6,1,1],#[1,1,9,9,9,1,1,1,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,1,9,9,9,9,9,1,1,1,9,1,9,1,1],#[1,1,10,10,10,1,1,1,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,1,1,10,10,10,10,1,1,1,1,10,10,1,1],#[1,1,1,14,14,1,1,1,14,14,14,14,14,14,14,14,14,14,14,14,1,14,14,14,14,14,14,1,14,14,14,14,14,14,1,1,14,14,14,14,14,1,1,1,14,14,14,1,1],#[1,1,15,15,15,1,1,1,15,15,15,15,15,15,1,15,15,15,15,15,15,15,15,15,15,15,15,15,1,15,15,15,15,15,15,1,15,15,15,15,15,1,1,1,15,15,15,1,1],#[1,1,16,16,16,1,1,1,16,16,16,16,16,16,16,16,16,16,16,16,1,16,16,16,16,16,16,16,16,16,16,16,16,16,1,1,16,16,16,16,16,1,1,1,1,16,1,1,1],#[1,1,17,17,17,1,1,1,17,1,17,1,17,17,17,1,17,17,17,1,17,17,17,17,17,17,17,17,17,1,17,17,17,1,17,1,17,1,17,1,17,1,1,1,17,17,17,1,1],#[1,1,19,19,19,1,1,1,19,1,19,1,19,19,19,1,19,19,19,1,19,19,19,19,19,19,19,19,19,1,19,19,19,1,19,1,19,1,19,1,19,1,1,1,19,19,19,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,21,1,1,1,1,1,1,1,21,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,22,22,22,1,1,1,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,22,22,1,1,1,22,22,1,1,1],#[1,1,23,23,23,1,1,1,23,1,23,23,23,23,23,1,23,23,23,1,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,1,23,23,23,1,23,1,1,1,23,23,23,1,1],#[1,1,1,14,14,1,1,1,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,1,1,14,14,14,14,14,1,1,1,14,14,14,1,1],#[1,1,17,17,17,1,1,1,17,1,17,1,17,17,17,1,17,17,17,1,17,17,17,17,17,17,17,17,17,1,17,17,17,1,17,1,17,1,17,1,1,1,1,1,17,17,17,1,1],#[1,1,19,19,19,1,1,1,1,1,19,1,19,19,19,1,19,19,19,1,19,19,19,19,19,19,19,19,19,1,19,19,19,1,19,1,19,1,19,1,1,1,1,1,19,19,19,1,1],#[1,1,22,22,22,1,1,1,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,22,22,22,1,22,22,22,22,22,1,1,1,22,22,1,1,1],#[1,1,23,23,23,1,1,1,1,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,23,23,23,23,23,1,23,23,23,23,1,1,1,1,23,23,23,1,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,1,0,0,2,3,0,0,0,4,5,6,7,0,8,0,9,10,11,0,0,0,2,12,0,0,0,6,0,13,0,0,0,14,0,0,0,0,0,15,0,16,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g6Credit,fun _ _ => 0,fun _ _ => 0,g9Credit,g10Credit,fun _ _ => 0,g12Credit,fun _ _ => 0,g14Credit,g15Credit,g16Credit,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[577487,597647,604536,635117,609047,727101,622719,710996,679773,781428,617483,878722,610878,768762,831105,885910,605155,889473,609355,900900,818659,767154,626155,1520067,609047,664997,679773,869000,577487,1075958,577487,885910,710355,664795,736693,1535187,577487,674875,697077,1031940,577487,1549293,577487,869067,933998,703435,577487,1700493,622719] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-11856),(-202192),(-252570),(-201090),0,0,0,(-301075),(-430854),(-468042),(-430520),(-299201),0,(-202513),(-430855),(-536327),(-556907),(-536327),(-429961),(-197392),(-252772),(-468794),(-556907),(-577487),(-556907),(-467413),(-250730),(-202513),(-430573),(-536327),(-556907),(-536327),(-429680),(-197110),0,(-299574),(-430015),(-468104),(-429680),(-299900),0,0,0,(-197060),(-252553),(-195695),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenReverseThirdLastChildFiveCharts
abbrev ActualThirdLastChild : Prop := OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2
theorem receiver (every : ∀q:Equiv.Perm Cell,q 47=0 → q 23=48 → q 35=6 → q 41=42 → q 11=43 → q 17=35 → q 44=47 → q 19=41 → q 29=5 → q 39=7 → q 20=13 → q 43≠1 → q 43≠28 → trueScore q≤57192) : ActualThirdLastChild := by
 intro g inj a48 a24 a36 a42 a12 a18 a45 a20 a30 a40 a21 excluded0 excluded1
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
 have p45:q 44=47:=by rw [coords,a45];rfl
 have p20:q 19=41:=by rw [coords,a20];rfl
 have p30:q 29=5:=by rw [coords,a30];rfl
 have p40:q 39=7:=by rw [coords,a40];rfl
 have p21:q 20=13:=by rw [coords,a21];rfl
 have n0:q 43≠1:=by
  intro equality
  apply excluded0
  apply SevenOneOriginalBoard.idxSep
  exact equality
 have n1:q 43≠28:=by
  intro equality
  apply excluded1
  apply SevenOneOriginalBoard.idxSep
  exact equality
 have solved:=every q p48 p24 p36 p42 p12 p18 p45 p20 p30 p40 p21 n0 n1
 change SevenMixedOriginalObjective.registered g≤4*(57192:ℤ)
 have eq:SevenMixedOriginalObjective.registered g=4*trueScore q:=SevenOneOriginalBoard.scale g
 omega
def freeSeats : List Cell := [1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46]
def twentyOne : List Cell := [4,12,13,20]
def expected (i:Cell) : List Cell := if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [43] else if i=17 then [35] else if i=44 then [47] else if i=19 then [41] else if i=29 then [5] else if i=39 then [7] else if i=20 then twentyOne else freeSeats
theorem firstExactly : ∀i,GridPrices.ActualWholeThirdDirectGroup0First.allowed i=expected i:=by decide +kernel
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=43) (p17:q 17=35) (p44:q 44=47) (p19:q 19=41) (p29:q 29=5) (p39:q 39=7) (h21:q 20∈([5,13,4,20,12]:List Cell)) : ∀i,q i∈GridPrices.ActualWholeThirdDirectGroup0First.allowed i:=by
 intro i
 rw [firstExactly]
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
 by_cases e44:i=44
 · subst i;change q 44∈([47]:List Cell);exact List.mem_singleton.mpr p44
 simp only [if_neg e44]
 by_cases e19:i=19
 · subst i;change q 19∈([41]:List Cell);exact List.mem_singleton.mpr p19
 simp only [if_neg e19]
 by_cases e29:i=29
 · subst i;change q 29∈([5]:List Cell);exact List.mem_singleton.mpr p29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([7]:List Cell);exact List.mem_singleton.mpr p39
 simp only [if_neg e39]
 have vacant:q i∉([0,48,6,42,43,35,47,41,5,7]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h47|h23|h35|h41|h11|h17|h44|h19|h29|h39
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
 by_cases hi:i=20
 · subst i
   simp only [if_pos rfl]
   have tt:∀s:Cell,s∉([0,48,6,42,43,35,47,41,5,7]:List Cell) → s∈([5,13,4,20,12]:List Cell) → s∈twentyOne:=by decide +kernel
   exact tt _ vacant h21
 simp only [if_neg hi]
 have tt:∀s:Cell,s∉([0,48,6,42,43,35,47,41,5,7]:List Cell) → s∈freeSeats:=by decide +kernel
 exact tt _ vacant
end SevenReverseThirdLastChildFiveCharts

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,12,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,4,12,20,27,34],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[2,3,4,11,12,14,21,28,29,33,36,37,39,40,45],[28,36,44,45],[43],[2,3,4,20,27,34],[14,21,28],[20,27,34,44,45,46],[35],[41],[4,13,20],[2,3,4,14,20,27,28,34,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[1,2,4,13,20,27,34],[5],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[2,3,4,8,9,10,11,12,14,15,19,21,22,26,27,28,29,33,36,37,38,39,40,45],[7],[42],[1,2,4,13,14,20,28,34,44,46],[47],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,4,6,7,8,4,9,4,10,11,12,2,13,2,14,15,16,17,18,4,19,7,20,0,21,0,12,6,22,6,23,0,24,6,25,0,26,0,27,28,19,0,29,4]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
end ActualWholeThirdDirectGroup0Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
def nextRoom : ℤ := 9475
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈ActualWholeThirdDirectGroup0Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount1 : certifiedAccount 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount2 : certifiedAccount 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount3 : certifiedAccount 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-169) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
theorem sparseTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have t : ∀j:Fin 25,∀b,directTag book j.val b=true:=by decide +kernel
  exact t ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
def paidAndAdmissible (i s:Cell) : Bool := (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈ActualWholeThirdDirectGroup0Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))
def verifiedLedger (i:Cell) : Bool := (allowed i).all (paidAndAdmissible i)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem physicalPage0 : everyActualRow verifiedLedger 0=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem physicalPage1 : everyActualRow verifiedLedger 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem physicalPage2 : everyActualRow verifiedLedger 2=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem physicalPage3 : everyActualRow verifiedLedger 3=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem physicalPage4 : everyActualRow verifiedLedger 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem physicalPage5 : everyActualRow verifiedLedger 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem physicalPage6 : everyActualRow verifiedLedger 6=true := by decide +kernel
theorem bothAtPhysicalSeat (i s:Cell) (hs:s∈allowed i) : (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈ActualWholeThirdDirectGroup0Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))=true := by
  have pages (j:Fin 7) : everyActualRow verifiedLedger j=true := by
    fin_cases j
    · exact physicalPage0
    · exact physicalPage1
    · exact physicalPage2
    · exact physicalPage3
    · exact physicalPage4
    · exact physicalPage5
    · exact physicalPage6
  have row : verifiedLedger i=true := coveredBySevenActualRows verifiedLedger pages i
  exact List.all_eq_true.mp row s hs
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup0First
theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈ActualWholeThirdDirectGroup0Terminal.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed ActualWholeThirdDirectGroup0Terminal.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
  · intro d hd
    obtain ⟨l,u⟩:=Finset.mem_Icc.mp hd
    interval_cases d
    · exact actualAccount1
    · exact actualAccount2
    · exact actualAccount3
    · exact actualAccount4
    · exact actualAccount5
    · exact actualAccount6
    · exact actualAccount7
    · exact actualAccount8
    · exact actualAccount9
    · exact actualAccount10
    · exact actualAccount11
    · exact actualAccount12
    · exact actualAccount13
    · exact actualAccount14
    · exact actualAccount15
    · exact actualAccount16
    · exact actualAccount17
    · exact actualAccount18
    · exact actualAccount19
    · exact actualAccount20
    · exact actualAccount21
    · exact actualAccount22
    · exact actualAccount23
    · exact actualAccount24
  · intro j s hs
    rw [actualTileInvoiceExact book joint sparseTags j s]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (bothAtPhysicalSeat j s hs)).1
  · intro j s hs miss
    rw [actualTileInvoiceExact book joint sparseTags j s]
    have hh := (Bool.and_eq_true_iff.mp (bothAtPhysicalSeat j s hs)).2
    simp only [decide_eq_false miss,Bool.false_or] at hh
    exact of_decide_eq_true hh
end ActualWholeThirdDirectGroup0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,12,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,4,12,20,27,34],[2,3,4,8,12,14,20,21,27,28,34,36,40,45,46],[2,3,4,11,12,14,21,28,29,33,36,37,39,40,45],[28,36,45],[43],[2,3,4,20,27,34],[14,21,28],[20,27,34,45,46],[35],[41],[4,13,20],[2,3,4,14,20,27,28,34,40,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,45,46],[1,2,4,13,20,27,34],[5],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[2,3,4,8,9,10,11,12,14,15,19,21,22,26,27,28,29,33,36,37,38,39,40,45],[7],[42],[44],[47],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,4,6,7,8,4,9,4,10,11,12,2,13,2,14,15,16,17,18,4,19,7,20,0,21,0,12,6,22,6,23,0,24,6,25,0,26,0,27,28,19,0,29,4]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1,2,3,4],[0,1,2,3,4,5,6],[4,5,6],[6],[0,2,3,4],[2,3,4,6],[5],[0,1,2],[0,2,3,4,5,6],[0],[1],[2,3,4,5,6],[0,1,2,3,4,5],[0,1,3],[3,4,6],[4,6],[1,2,4,6],[2]]
def viewRow : Array ℕ := #[0,1,1,2,2,3,2,4,4,5,2,6,2,7,0,8,1,9,1,9,10,11,1,6,2,4,4,3,0,12,0,8,4,4,4,12,0,4,4,13,0,6,0,6,6,4,0,12,2,0,1,1,2,2,14,2,4,15,16,2,13,2,8,12,17,1,12,1,6,18,11,1,6,2,4,15,19,0,9,0,17,4,4,4,6,0,4,4,12,0,12,0,20,9,4,0,12,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 672*((u:ℤ)-3),fun k u => 0+(-672)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,672,3007,487,(-302),14078],#[0,664,(-176),487,(-353),311,(-529)],#[0,0,0,0,0,0,0],#[0,0,0,664,(-176),0,(-353)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r27,#[0,0,0,664,(-176),0,(-353)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[134],#[(-706),134,(-529),311,(-353),487,(-176)],#[(-706),134,(-529),311,(-353),487,(-176),664,0,840,3360,7560,13440],#[29534,20294,12734,6854,2654,134,(-706),134,(-529),311,(-353),487,(-176),664,0,840,3360,7560,13440],#[120607,101287,83647,67687,53407,40807,29887,20647,13087,7207,3007,487,(-353),487,(-176),664,0,840,3360,7560,13440,21000,30240,41160,53760],#[242407,214687,188647,164287,141607,120607,101287,83647,67687,53407,40807,29887,20647,13087,7207,3007,487,(-353),487,(-176),664,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[444007,406207,370087,335647,302887,271807,242407,214687,188647,164287,141607,120607,101287,83647,67687,53407,40807,29887,20647,13087,7207,3007,487,(-353),487,(-176),664,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[444007,406207,370087,335647,302887,271807,242407,214687,188647,164287,141607,120607,101287,83647,67687,53407,40807,29887,20647,13087,7207,3007,487,(-353),487,(-176),664,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000],G7R.r10,#[706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000],#[756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,840,4536,3192,2570,20345],#[0,840,1285,2125,2570,3410,3856],#[0,0,0,0,0,0,0],#[0,0,0,0,445,0,1730],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r31,#[0,0,0,0,445,0,1730],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[4300],#[4745,4300,3460,3015,2175,1730,890],#[6820,4300,3460,3015,2175,1730,890,445,0,840,3360,7560,13440],#[11020,6820,4300,3460,3015,2175,1730,890,445,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[69770,55490,42890,31970,22730,15170,9290,5090,2570,1730,1285,445,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[190730,166370,143690,122690,103370,85730,69770,55490,42890,31970,22730,15170,9290,5090,2570,1730,1285,445,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[372170,337730,304970,273890,244490,216770,190730,166370,143690,122690,103370,85730,69770,55490,42890,31970,22730,15170,9290,5090,2570,1730,1285,445,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[408290,372170,337730,304970,273890,244490,216770,190730,166370,143690,122690,103370,85730,69770,55490,42890,31970,22730,15170,9290,5090,2570,1730,1285,445,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760],#[658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000],#[971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000],#[971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,739,(-605),554,(-538),39043],#[0,0,0,0,0,0,(-605)],#[0,0,0,0,(-605),0,0],#[0,0,0,0,0,0,0],#[0,0,739,(-605),554,(-538),39043],#[0,0,0,0,0,0,0],#[0,0,(-605),(-605),(-1210),(-1210),(-1814)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-1815)],#[(-2420),(-1815),(-1815),(-1210),(-1210),(-605),(-605)],#[(-2957),(-2353),(-3024),(-2420),(-2420),(-1815),(-1815),(-1210),(-1210),(-605),(-605),0,0],#[24528,12768,4368,(-672),(-2352),(-1748),(-2419),(-1815),(-1815),(-1210),(-1210),(-605),(-605),0,0,1680,6720,15120,26880],#[133728,105168,79968,58128,39648,24528,12768,4368,(-672),(-2352),(-1748),(-2419),(-1815),(-1815),(-1210),(-1210),(-605),(-605),0,0,1680,6720,15120,26880,42000],#[327466,282106,240106,201466,166186,134266,105706,80506,58666,40186,25066,13306,4906,(-134),(-1814),(-1210),(-1210),(-605),(-605),0,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[327466,282106,240106,201466,166186,134266,105706,80506,58666,40186,25066,13306,4906,(-134),(-1814),(-1210),(-1210),(-605),(-605),0,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,2268,1159,3914,3931,45545],#[0,1680,0,4452,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,2268,1159,3914,3931,45545],#[0,0,0,0,0,0,0],#[0,1680,2772,4452,5544,7224,6703],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[9542],#[10634,9542,7862,8383,6703,5611,3931],#[10634,9542,7862,8383,6703,5611,3931,2839,1159,1680,0,1680,6720],#[10634,9542,7862,8383,6703,5611,3931,2839,1159,1680,0,1680,6720,15120,26880,42000,60480,82320,107520],#[71114,52634,37514,25754,17354,12314,10634,9542,7862,8383,6703,5611,3931,2839,1159,1680,0,1680,6720,15120,26880,42000,60480,82320,107520],#[209983,174703,142783,114223,89023,67183,48703,33583,21823,13423,8383,6703,7224,5544,4452,2772,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920],#[436783,384703,335983,290623,248623,209983,174703,142783,114223,89023,67183,48703,33583,21823,13423,8383,6703,7224,5544,4452,2772,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,8736,13104,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,10920,0,0,0,0,0,0,15960,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,14280⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,185,0,0,0,26981],#[0,0,0,0,2520,0,0],#[0,0,840000,0,0,0,0],G7R.r27,#[0,2520,2520,2520,2520,2520,2520],#[0,0,0,0,0,0,0],#[0,0,185,0,0,0,26981]]
def a7v0Reserve : Array (Array ℤ) := #[#[2520],#[2520,2520,2520,2520,2520,2520,0],#[25200,12600,5040,2520,2520,2520,2520,2520,2520,0,0,0,0],#[42840,25200,12600,5040,2520,2520,2520,2520,2520,2520,0,0,0,185,0,2520,10080,22680,40320],#[42840,25200,12600,5040,2520,2520,2520,2520,2520,2520,0,0,0,185,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[231101,188261,150461,117701,89981,63000,40320,22680,10080,2520,0,0,0,185,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[593981,520901,452861,389861,331901,278981,231101,188261,150461,117701,89981,63000,40320,22680,10080,2520,0,0,0,185,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,50,1226,2402,2570,32945],#[0,0,0,1176,2352,0,2453],#[0,0,0,0,0,0,101],G7R.r31,#[0,5863,1344,2520,5191,3746,3797],#[0,0,0,0,0,0,0],#[0,0,50,1226,2402,2570,32945]]
def a7v1Reserve : Array (Array ℤ) := #[#[6350],#[6401,6350,6300,5124,3948,3780,2604],#[29148,16548,8988,6468,6300,5124,3948,3897,3847,2671,1495,1327,151],#[198022,160222,127462,97087,69367,46687,29047,16447,8887,6367,6199,5023,3847,3796,3746,2570,1394,1226,50],#[240862,198022,160222,127462,97087,69367,46687,29047,16447,8887,6367,6199,5023,3847,3796,3746,2570,1394,1226,50,0,2520,10080,22680,40320],#[599945,526865,458825,395825,337865,284945,237065,194225,156425,123665,93290,65570,42890,25250,12650,5090,2570,2402,1226,50,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[599945,526865,458825,395825,337865,284945,237065,194225,156425,123665,93290,65570,42890,25250,12650,5090,2570,2402,1226,50,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,739,5334,0,0,0,689,0,0,0,4838,0,(-739),0,0,0,0,0,5905,(-2344),0,0,0,0,0,2722,(-1168),0,0,0,0,0,8602,0,2369,0,0,0,689,0,0,0,0,731,8190,0,0],G7R.r34,G7R.r0,G7R.r34,G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,3208⟩
def g9Rent : Array (Array ℤ) := #[G7R.r25,G7R.r0,G7R.r25,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,5359⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,1680,0,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,8400⟩
def g11Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,739,2520,0,0,0,0,7594,0,7594,2570,0,0,(-1025),0,0,0,2906,36120,0,(-185),7594,0,7594,2386,0,0,0,(-134),202,2218,0,0,0,0,0,31382,0,0,0],#[0,0,0,739,(-3461),0,0,0,0,0,0,0,0,0,(-3763),0,0,0,0,0,31819,0,0,0,0,0,0,1966,(-10198),0,0,0,0,0,941,0,0,0,0,0,2218,0,0,0,0,151402,(-3763),0,0],#[0,0,0,2016,6384,0,0,0,2688,0,0,0,6720,0,252,0,0,0,0,0,6720,(-689),0,0,0,0,0,4200,(-353),0,0,0,0,0,9240,0,4015,0,0,0,2218,0,0,0,0,1478,8711,0,0],G7R.r0]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,2956⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,538,3998,0,0,0,1478,4032,0,4032,4049,0,0,(-1226),0,0,0,2705,44318,0,1294,4032,0,4032,3864,0,0,0,1344,0,3696,0,0,0,0,0,39581,0,0,0],#[0,0,0,4754,14834,0,0,0,(-958),6602,0,8954,5762,0,6014,6434,0,0,0,9005,16514,34,0,0,0,0,0,8954,5410,6250,0,0,0,8820,19034,0,370,6300,0,8652,1260,0,0,0,0,4217,17161,0,0],#[0,0,0,2738,8786,0,0,0,1730,0,0,0,5762,0,2654,0,0,0,0,0,9122,34,0,0,0,0,0,4922,2050,0,0,0,0,0,11642,0,3058,0,0,0,1260,0,0,0,0,2201,11113,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,5292⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,100397,99221,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100800,0,0,0,0,0,0,103320,0,0,0,0,0,0,100800,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r15,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,113400⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7459,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g16Rent : Array (Array ℤ) := #[G7R.r39,G7R.r39,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,10172⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2789),2352,0,0,0,(-168),(-2654),0,(-2654),2402,0,0,(-4553),0,0,0,(-622),0,0,(-353),(-2654),0,(-2654),2218,0,0,0,(-302),(-3326),2050,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-1176),1344,8635,3696,5544,0,0,1176,0,0,0,3746,0,1495,6871,0,0,0,10802,10416,0,991,0,0,0,3562,0,0,151,1042,8098,3394,1042,0,0,0,0,5678,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,3393⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-1109),2352,0,0,0,(-168),2386,0,2386,2402,0,0,(-2873),0,0,0,1058,0,0,(-353),2386,0,2386,2218,0,0,0,(-302),(-1646),2050,0,0,0,0,0,0,0,0,0],#[0,0,0,5712,15792,0,0,0,0,7560,16531,9912,6720,0,6972,7392,0,0,0,9962,0,991,14767,0,0,0,18698,9912,6367,7207,0,0,0,9778,0,0,1327,7258,15994,9610,2218,0,0,0,0,5174,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,9609⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r21,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,12600,16800,0,0,0,0,0,0,0,0,0,8282,0,0,0,0,0,(-16800),0,0,0,0,0,0,15574,14112,0,0,0,0,0,16598,0,0,0,0,0,17707,0,0,0,0,(-138600),19429,0,0],G7R.r0]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,16800⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-9072),(-6821),(-6720),10248,0,0,(-9240),0,0,0,(-6670),0,0,(-8585),0,0,0,(-4654),0,0,(-9425),0,0,0,(-6854),0,0,4855,(-9374),(-7358),(-7022),5746,0,0,0,0,0,0,0,0],#[0,0,0,2352,9072,0,0,0,0,17640,0,19992,6720,0,252,17472,0,0,0,20042,10752,(-2369),0,0,0,0,0,6552,(-353),17287,0,0,0,19858,13272,0,1327,17338,0,19690,2218,0,0,0,0,1814,11399,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,2217⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,some g11,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[387206,407366,414758,445872,422100,526176,432785,520305,482160,538625,428400,877716,421479,664373,603204,613250,411432,887964,419832,900900,2302037,576140,427560,1521576,422100,476835,482160,6539400,387206,1076964,387206,613250,519456,463176,548336,1536696,387206,477792,505059,1031940,387206,1547784,387206,659400,935004,504672,387206,1698984,432785] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-5682180),(-10820),(-60060),(-4200),0,0,0,(-111552),(-241332),(-278141),(-238980),(-104832),(-1482180),(-13020),(-241500),(-346046),(-366626),(-346046),(-238930),(-2520),(-64781),(-279905),(-366626),(-387206),(-366626),(-275974),(-55860),(-13625),(-241685),(-346046),(-366626),(-346046),(-239114),0,0,(-110225),(-241634),(-278678),(-239282),(-109334),0,0,0,0,(-60598),(-1873),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenReverseThirdLastChildFiveCharts
theorem toBranch100 (q:Equiv.Perm Cell) (hc:q 43=44) (before:∀j,q j∈GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed j) : ∀j,q j∈GridPrices.ActualWholeThirdDirectGroup100Terminal.allowed j := by
 have incl : ∀ (i s:Cell),s∈GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed i → (i=43 ↔ s=44) → s∈GridPrices.ActualWholeThirdDirectGroup100Terminal.allowed i := by decide +kernel
 intro j
 apply incl j (q j) (before j)
 constructor
 · intro e;simpa only [e] using hc
 · intro e;exact q.injective (e.trans hc.symm)
end SevenReverseThirdLastChildFiveCharts

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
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
  · exact straightPriceReceipt 420 3 proj true (-672) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices



open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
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
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup100Terminal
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
end ActualWholeThirdDirectGroup100Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,12,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,4,12,20,27,34],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[2,3,4,11,12,14,21,28,29,33,36,37,39,40,45],[28,36,44,45],[43],[2,3,4,20,27,34],[14,21,28],[20,27,34,44,45,46],[35],[41],[4,13,20],[2,3,4,14,20,27,28,34,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[1,2,4,13,20,27,34],[5],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[2,3,4,8,9,10,11,12,14,15,19,21,22,26,27,28,29,33,36,37,38,39,40,45],[7],[42],[13,28],[47],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,4,6,7,8,4,9,4,10,11,12,2,13,2,14,15,16,17,18,4,19,7,20,0,21,0,12,6,22,6,23,0,24,6,25,0,26,0,27,28,19,0,29,4]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1,2,3,4],[0,1,2,3,4,5,6],[4,5,6],[6],[0,2,3,4],[2,3,4,6],[5],[0,1,2],[0,2,3,4,5,6],[0],[1],[1,4],[2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3],[4,6],[1,2,4,6],[0,6]]
def viewRow : Array ℕ := #[0,1,1,2,2,3,2,4,4,5,2,6,2,7,0,8,1,9,1,9,10,11,1,6,2,4,4,3,0,12,0,8,4,4,4,12,0,4,4,13,0,6,0,14,6,4,0,12,2,0,1,1,2,2,15,2,4,16,17,2,13,2,8,12,8,1,12,1,6,18,11,1,6,2,4,16,19,0,9,0,8,4,4,4,6,0,4,4,12,0,12,0,20,9,4,0,12,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 662*((u:ℤ)-3),fun k u => 0+(-662)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,2176,4346,2291,2902,17099],#[0,840,1451,2291,2902,3742,4353],#[0,0,0,0,0,0,0],#[0,0,0,840,1451,0,2902],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r27,#[0,0,0,840,1451,0,2902],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,2062,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[8706],#[9317,8706,7866,7255,6415,5804,4964],#[11226,8706,7866,7255,6415,5804,4964,4353,3513,2902,2062,1451,840],#[61626,49026,38106,28866,21306,15426,11226,8706,7866,7255,6415,5804,4964,4353,3513,2902,2062,1451,840],#[169604,146924,125924,106604,88964,73004,58724,46124,35204,25964,18404,12524,8324,5804,4964,4353,3513,2902,2062,1451,840,0,840,3360,7560],#[308204,277124,247724,220004,193964,169604,146924,125924,106604,88964,73004,58724,46124,35204,25964,18404,12524,8324,5804,4964,4353,3513,2902,2062,1451,840,0,840,3360,7560,13440],#[529964,488804,449324,411524,375404,340964,308204,277124,247724,220004,193964,169604,146924,125924,106604,88964,73004,58724,46124,35204,25964,18404,12524,8324,5804,4964,4353,3513,2902,2062,1451,840,0,840,3360,7560,13440],#[529964,488804,449324,411524,375404,340964,308204,277124,247724,220004,193964,169604,146924,125924,106604,88964,73004,58724,46124,35204,25964,18404,12524,8324,5804,4964,4353,3513,2902,2062,1451,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000],#[809302,758062,708502,660622,614422,569902,527062,485902,446422,408622,372502,338062,305302,274222,244822,217102,191062,166702,144022,123022,103702,86062,70102,55822,43222,32302,23062,15502,9622,5422,2902,2062,2902,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[809302,758062,708502,660622,614422,569902,527062,485902,446422,408622,372502,338062,305302,274222,244822,217102,191062,166702,144022,123022,103702,86062,70102,55822,43222,32302,23062,15502,9622,5422,2902,2062,2902,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000],#[862222,809302,758062,708502,660622,614422,569902,527062,485902,446422,408622,372502,338062,305302,274222,244822,217102,191062,166702,144022,123022,103702,86062,70102,55822,43222,32302,23062,15502,9622,5422,2902,2062,2902,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000],G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,757,3366,1750,1985,19422],#[0,757,(-83),675,910,1667,1903],#[0,0,0,0,0,0,0],#[0,0,0,757,(-83),0,910],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r31,#[0,0,0,840,(-83),0,910],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,1903],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[2494],#[1654,2494,1737,1501,744,509,(-249)],#[2730,2577,1737,2577,1820,1667,827,674,(-166),674,(-83),757,0],#[3570,2730,2577,1737,2577,1820,1667,827,674,(-166),674,(-83),757,0,840,3360,7560,13440,21000],#[23813,16253,10373,6173,3653,2813,2660,1820,2660,1903,1750,910,757,(-83),757,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[104453,86813,70853,56573,43973,33053,23813,16253,10373,6173,3653,2813,2660,1820,2660,1903,1750,910,757,(-83),757,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[245573,217853,191813,167453,144773,123773,104453,86813,70853,56573,43973,33053,23813,16253,10373,6173,3653,2813,2660,1820,2660,1903,1750,910,757,(-83),757,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[274973,245573,217853,191813,167453,144773,123773,104453,86813,70853,56573,43973,33053,23813,16253,10373,6173,3653,2813,2660,1820,2660,1903,1750,910,757,(-83),757,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[485743,446263,408463,372343,337903,305143,274063,244663,216943,190903,166543,143863,122863,103543,85903,69943,55663,43063,32143,22903,15343,9463,5263,2743,1903,2743,5263,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[757903,708343,660463,614263,569743,526903,485743,446263,408463,372343,337903,305143,274063,244663,216943,190903,166543,143863,122863,103543,85903,69943,55663,43063,32143,22903,15343,9463,5263,2743,1903,2743,5263,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[757903,708343,660463,614263,569743,526903,485743,446263,408463,372343,337903,305143,274063,244663,216943,190903,166543,143863,122863,103543,85903,69943,55663,43063,32143,22903,15343,9463,5263,2743,1903,2743,5263,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,1196,(-815),1196,115,39512],#[0,0,0,0,0,865,(-815)],#[0,0,0,1680,0,0,0],#[0,0,0,0,0,0,0],#[0,0,1196,(-815),1196,115,39512],#[0,0,0,0,0,0,0],#[0,1680,0,865,(-815),51,(-1629)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-765)],#[(-2445),(-765),(-1630),50,(-1630),50,(-815)],#[(-1514),(-764),(-2444),(-764),(-2444),(-764),(-1630),50,(-815),865,(-815),865,0],#[25366,13606,5206,166,(-1514),(-764),(-2444),(-764),(-1630),50,(-815),865,(-815),865,0,1680,6720,15120,26880],#[134566,106006,80806,58966,40486,25366,13606,5206,166,(-1514),(-764),(-2444),(-764),(-1630),50,(-815),865,(-815),865,0,1680,6720,15120,26880,42000],#[327651,282291,240291,201651,166371,134451,105891,80691,58851,40371,25251,13491,5091,51,(-1629),51,(-815),865,0,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[327651,282291,240291,201651,166371,134451,105891,80691,58851,40371,25251,13491,5091,51,(-1629),51,(-815),865,0,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,1680,993,2673,1985,44622],#[0,1680,993,5886,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,1680,993,2673,1985,44622],#[0,0,0,0,0,0,0],#[0,4550,993,2673,1985,4811,2978],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[5650],#[4963,5650,3970,4658,2978,3665,1985],#[4963,5650,3970,4658,2978,3665,1985,2673,993,1680,0,1680,6720],#[4963,5650,3970,4658,2978,3665,1985,2673,993,1680,0,1680,6720,15120,26880,42000,60480,82320,107520],#[65443,46963,31843,20083,11683,6643,4963,5650,3970,4658,2978,3665,1985,2673,993,1680,0,1680,6720,15120,26880,42000,60480,82320,107520],#[206258,170978,139058,110498,85298,63458,44978,29858,18098,9698,4658,2978,3665,1985,2673,993,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920],#[433058,380978,332258,286898,244898,206258,170978,139058,110498,85298,63458,44978,29858,18098,9698,4658,2978,3665,1985,2673,993,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,10615,10080,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,14592,0,0,0,0,0,0,12536,0,0,0,0,0,0,18518,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,14280⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,1279,929,1394,1858,28655],#[0,0,929,1394,4855,0,0],#[0,465,2985,0,0,0,0],G7R.r27,#[0,2520,3850,3449,8591,4378,4843],#[0,0,0,0,0,0,0],#[0,0,1279,929,1394,1858,28655]]
def a7v0Reserve : Array (Array ℤ) := #[#[8094],#[8560,8095,7630,7165,6701,6236,3717],#[19766,12206,9686,7166,6701,6236,5772,5307,4843,2323,1858,1394,929],#[47021,29381,16781,9221,6701,6236,5772,5307,4843,4378,1858,1394,929,1279,0,2520,10080,22680,40320],#[47021,29381,16781,9221,6701,6236,5772,5307,4843,4378,1858,1394,929,1279,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[232775,189935,152135,119375,91655,64858,42178,24538,11938,4378,1858,1394,929,1279,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[595655,522575,454535,391535,333575,280655,232775,189935,152135,119375,91655,64858,42178,24538,11938,4378,1858,1394,929,1279,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,904,993,1896,1985,32022],#[0,0,0,75072,47479,0,1985],#[0,0,0,0,0,0,993],G7R.r31,#[0,89,993,1082,1985,2075,2978],#[0,0,0,0,0,0,0],#[0,0,904,993,1896,1985,32022]]
def a7v1Reserve : Array (Array ℤ) := #[#[5955],#[6045,5955,5052,4963,4059,3970,3067],#[28636,16036,8476,5956,5053,4963,4060,3970,3067,2978,2074,1985,1082],#[196280,158480,125720,95683,67963,45283,27643,15043,7483,4963,4060,3970,3067,2978,2074,1985,1082,993,89],#[239120,196280,158480,125720,95683,67963,45283,27643,15043,7483,4963,4060,3970,3067,2978,2074,1985,1082,993,89,0,2520,10080,22680,40320],#[599022,525942,457902,394902,336942,284022,236142,193302,155502,122742,92705,64985,42305,24665,12065,4505,1985,1896,993,904,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[599022,525942,457902,394902,336942,284022,236142,193302,155502,122742,92705,64985,42305,24665,12065,4505,1985,1896,993,904,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,1101,993,0,0,0,134,0,0,0,3417,0,1635,0,0,0,0,0,4385,(-2565),0,0,0,0,0,1489,16736,0,0,0,0,0,6860,0,(-1285),0,0,0,(-1203),0,0,0,(-64),(-2647),(-146),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,662,0,0,0,0,0,0,2475,0,0,0,0,0,0,0,0,0,(-4251),(-197),(-3258),0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3825,0,0,0,0,0,0,2475,0,0,0,0,0,0,0,0,0,(-4251),(-197),(-3258),0,0],G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,897⟩
def g9Rent : Array (Array ℤ) := #[G7R.r23,G7R.r0,G7R.r23,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,6121⟩
def g10Rent : Array (Array ℤ) := #[G7R.r20,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,8400⟩
def g11Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,993,993,0,0,0,375,7229,0,7229,2361,0,0,(-815),0,0,0,1171,35407,0,490,7229,0,7229,2475,0,0,0,1858,1107,2851,0,0,0,0,0,32105,0,0,0],#[0,0,0,50648,24735,0,0,0,0,0,0,0,0,0,(-5015),0,0,0,0,0,(-3029),0,0,0,0,0,0,4155,(-5116),0,0,0,0,0,267,0,0,0,0,0,2851,0,0,0,(-3748),20465,47562,0,0],#[0,0,0,1744,1209,0,0,0,3023,0,0,0,4569,0,5040,0,0,0,0,0,5721,1680,0,0,0,0,0,3665,21592,0,0,0,0,0,9647,0,4505,0,0,0,2851,0,0,0,4836,2348,4423,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-5912),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,(-1891)⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-248),1432,0,0,0,815,2628,0,2628,2800,0,0,(-2055),0,0,0,(-70),42566,0,929,2628,0,2628,2915,0,0,0,2297,(-134),3290,0,0,0,0,0,39264,0,0,0],#[0,0,0,3735,8903,0,0,0,(-1349),5835,0,6828,2845,0,10086,6211,0,0,0,8196,14738,1686,0,0,0,0,0,7643,26638,6325,0,0,0,8311,18665,0,134,7694,0,8686,1126,0,0,0,11206,4340,12116,0,0],#[0,0,0,1699,2845,0,0,0,1298,0,0,0,2845,0,6675,0,0,0,0,0,7356,1635,0,0,0,0,0,3621,23227,0,0,0,0,0,11283,0,2781,0,0,0,1126,0,0,0,6472,2304,6058,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,3754⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,27720,50400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100800,0,0,0,0,0,0,103320,0,0,0,0,0,0,100800,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r15,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,113400⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,16552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6523,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1273),2170,(-1273),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1273),2087,(-1273),0,0],G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,5447⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2367),993,0,0,0,375,(-2851),0,(-2851),2361,0,0,(-4175),0,0,0,(-2189),0,0,490,(-2851),0,(-2851),2475,0,0,0,1858,(-2253),2851,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-528),1616,9329,2609,3665,0,0,1992,0,0,0,3977,0,4187,7522,0,0,0,9507,10144,0,2106,0,0,0,4092,0,0,955,3475,9444,4467,1947,0,0,0,0,6841,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,4467⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-687),993,0,0,0,375,2189,0,2189,2361,0,0,(-2495),0,0,0,(-509),0,0,490,2189,0,2189,2475,0,0,0,1858,(-573),2851,0,0,0,0,0,0,0,0,0],#[0,0,0,5460,10627,0,0,0,375,7560,16953,8553,4569,0,11811,7935,0,0,0,9921,0,3411,15145,0,0,0,17131,9367,28363,8050,0,0,0,10035,0,0,1858,9418,17067,10411,2851,0,0,0,0,6065,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,10410⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,15120,0,0,0,0,0,0,535,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,29400,50400,0,0,0,0,0,0,0,0,0,81334,0,0,0,0,0,84000,0,0,0,0,0,0,79800,97987,0,0,0,0,0,84630,0,0,0,0,0,84668,0,0,0,81187,60187,30787,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18187,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,102187⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-9240),(-6567),(-8247),7929,0,0,(-8865),0,0,0,(-6879),0,0,(-8375),0,0,0,(-6389),0,0,(-8750),0,0,0,(-6765),0,0,5218,(-7382),(-6453),(-6389),6211,0,0,0,0,0,0,0,0],#[0,0,0,2100,3907,0,0,0,375,17640,0,18633,4569,0,5091,18015,0,0,0,20001,9743,51,0,0,0,0,0,6007,21643,18130,0,0,0,20115,13669,0,1858,19498,0,20491,2851,0,0,0,6211,2705,7121,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,2850⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,some g11,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[581159,601319,608701,640589,615268,722063,627092,713224,676168,732715,621988,877736,614028,859600,792151,807195,605188,887994,613588,900900,821184,836856,621148,1521546,615268,669824,676168,5057220,581159,1076944,581159,807195,713192,657205,740492,1536666,581159,671548,698028,1031940,581159,1547814,581159,859123,934984,698428,581159,1699014,627092] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-4200000),(-205106),(-254068),(-203121),0,0,0,(-304933),(-435088),(-471475),(-434095),(-300739),0,(-201937),(-434713),(-539999),(-560579),(-539999),(-432727),(-197285),(-256117),(-473283),(-560579),(-581159),(-560579),(-471297),(-250160),(-185385),(-434598),(-539999),(-560579),(-539999),(-432612),(-193359),0,(-303450),(-433230),(-471360),(-432237),(-302457),0,0,0,(-200817),(-253463),(-199907),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenReverseThirdLastChildFiveCharts
theorem toBranch101 (q:Equiv.Perm Cell) (hc:q 43∈([13,28]:List Cell)) (before:∀j,q j∈GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed j) : ∀j,q j∈GridPrices.ActualWholeThirdDirectGroup101Terminal.allowed j := by
 have incl : ∀ (i s:Cell),s∈GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed i → (i=43 → s∈([13,28]:List Cell)) → s∈GridPrices.ActualWholeThirdDirectGroup101Terminal.allowed i := by decide +kernel
 intro j
 apply incl j (q j) (before j)
 intro eq
 simpa only [eq] using hc
end SevenReverseThirdLastChildFiveCharts

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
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
  · exact straightPriceReceipt 420 3 proj true (-662) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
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
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup101Terminal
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
end ActualWholeThirdDirectGroup101Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,12,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,4,12,20,27,34],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[2,3,4,11,12,14,21,28,29,33,36,37,39,40,45],[28,36,44,45],[43],[2,3,4,20,27,34],[14,21,28],[20,27,34,44,45,46],[35],[41],[4,13,20],[2,3,4,14,20,27,28,34,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[1,2,4,13,20,27,34],[5],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[2,3,4,8,9,10,11,12,14,15,19,21,22,26,27,28,29,33,36,37,38,39,40,45],[7],[42],[2,4,20,34],[47],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,4,6,7,8,4,9,4,10,11,12,2,13,2,14,15,16,17,18,4,19,7,20,0,21,0,12,6,22,6,23,0,24,6,25,0,26,0,27,28,19,0,29,4]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1,2,3,4],[0,1,2,3,4,5,6],[4,5,6],[6],[0,2,3,4],[2,3,4,6],[5],[0,1,2],[0,2,3,4,5,6],[0],[1],[0,2,4],[2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3],[4,6],[1,2,4,6],[2,4,6]]
def viewRow : Array ℕ := #[0,1,1,2,2,3,2,4,4,5,2,6,2,7,0,8,1,9,1,9,10,11,1,6,2,4,4,3,0,12,0,8,4,4,4,12,0,4,4,13,0,6,0,14,6,4,0,12,2,0,1,1,2,2,15,2,4,16,17,2,13,2,8,12,8,1,12,1,6,18,11,1,6,2,4,16,19,0,9,0,8,4,4,4,6,0,4,4,12,0,12,0,20,9,4,0,12,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,5031,4600,6680,9200,23162],#[0,2520,4600,7120,9200,11720,13800],#[0,0,0,0,0,0,0],#[0,0,0,2520,4600,0,9200],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r27,#[0,0,0,2520,4600,0,9200],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,4600,0,9200,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[28440],#[30960,28440,26360,23840,21760,19240,17160],#[30960,28440,26360,23840,21760,19240,17160,14640,12560,10040,7960,5440,3360],#[81360,68760,57840,48600,41040,35160,30960,28440,26360,23840,21760,19240,17160,14640,12560,10040,7960,5440,3360],#[183040,160360,139360,120040,102400,86440,72160,59560,48640,39400,31840,25960,21760,19240,17160,14640,12560,10040,7960,5440,3360,840,0,840,3360],#[321640,290560,261160,233440,207400,183040,160360,139360,120040,102400,86440,72160,59560,48640,39400,31840,25960,21760,19240,17160,14640,12560,10040,7960,5440,3360,840,0,840,3360,7560],#[543400,502240,462760,424960,388840,354400,321640,290560,261160,233440,207400,183040,160360,139360,120040,102400,86440,72160,59560,48640,39400,31840,25960,21760,19240,17160,14640,12560,10040,7960,5440,3360,840,0,840,3360,7560],#[543400,502240,462760,424960,388840,354400,321640,290560,261160,233440,207400,183040,160360,139360,120040,102400,86440,72160,59560,48640,39400,31840,25960,21760,19240,17160,14640,12560,10040,7960,5440,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[816440,765200,715640,667760,621560,577040,534200,493040,453560,415760,379640,345200,312440,281360,251960,224240,198200,173840,151160,130160,110840,93200,77240,62960,50360,39440,30200,22640,16760,12560,10040,7960,5440,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[816440,765200,715640,667760,621560,577040,534200,493040,453560,415760,379640,345200,312440,281360,251960,224240,198200,173840,151160,130160,110840,93200,77240,62960,50360,39440,30200,22640,16760,12560,10040,7960,5440,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[869360,816440,765200,715640,667760,621560,577040,534200,493040,453560,415760,379640,345200,312440,281360,251960,224240,198200,173840,151160,130160,110840,93200,77240,62960,50360,39440,30200,22640,16760,12560,10040,7960,5440,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-1934),193,(-2422),(-380),16241],#[0,(-840),(-2158),(-4390),(-6324),(-7164),(-9098)],#[0,0,0,0,0,0,0],#[0,0,0,(-840),(-2774),0,(-6324)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r31,#[0,0,0,(-840),(-2774),0,(-6324)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,(-2774),0,(-6324)],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-14582)],#[(-16198),(-14582),(-12648),(-11808),(-9874),(-8258),(-6324)],#[(-15612),(-14582),(-12648),(-11808),(-9288),(-8258),(-6324),(-5484),(-2964),(-1934),0,840,3360],#[(-18132),(-15612),(-14582),(-12648),(-11808),(-9288),(-8258),(-6324),(-5484),(-2964),(-1934),0,840,3360,7560,13440,21000,30240,41160],#[8352,792,(-5088),(-9288),(-11808),(-12648),(-11808),(-9288),(-8258),(-6324),(-5484),(-2964),(-1934),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640],#[88992,71352,55392,41112,28512,17592,8352,792,(-5088),(-9288),(-11808),(-12648),(-11808),(-9288),(-8258),(-6324),(-5484),(-2964),(-1934),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640],#[230112,202392,176352,151992,129312,108312,88992,71352,55392,41112,28512,17592,8352,792,(-5088),(-9288),(-11808),(-12648),(-11808),(-9288),(-8258),(-6324),(-5484),(-2964),(-1934),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640],#[259512,230112,202392,176352,151992,129312,108312,88992,71352,55392,41112,28512,17592,8352,792,(-5088),(-9288),(-11808),(-12648),(-11808),(-9288),(-8258),(-6324),(-5484),(-2964),(-1934),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040],#[477516,438036,400236,364116,329676,296916,265836,236436,208716,182676,158316,135636,114636,95316,77676,61716,47436,34836,23916,14676,7116,1236,(-2964),(-5484),(-6324),(-5484),(-2964),(-1934),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000],#[749676,700116,652236,606036,561516,518676,477516,438036,400236,364116,329676,296916,265836,236436,208716,182676,158316,135636,114636,95316,77676,61716,47436,34836,23916,14676,7116,1236,(-2964),(-5484),(-6324),(-5484),(-2964),(-1934),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000],#[749676,700116,652236,606036,561516,518676,477516,438036,400236,364116,329676,296916,265836,236436,208716,182676,158316,135636,114636,95316,77676,61716,47436,34836,23916,14676,7116,1236,(-2964),(-5484),(-6324),(-5484),(-2964),(-1934),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,1680,(-183),1680,1968,41129],#[0,0,0,0,0,1497,(-183)],#[0,0,0,1497,(-183),0,0],#[0,0,0,0,0,0,0],#[0,0,1680,(-183),1680,1968,41129],#[0,0,0,0,0,0,0],#[0,5091,0,1315,(-365),1132,(-548)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[948],#[(-731),949,(-549),1131,(-366),1314,(-183)],#[1237,766,(-914),766,(-731),949,(-548),1132,(-366),1314,(-183),1497,0],#[28300,16540,8140,3100,1420,949,(-731),949,(-548),1132,(-365),1315,(-183),1497,0,1680,6720,15120,26880],#[137500,108940,83740,61900,43420,28300,16540,8140,3100,1420,949,(-731),949,(-548),1132,(-365),1315,(-183),1497,0,1680,6720,15120,26880,42000],#[328732,283372,241372,202732,167452,135532,106972,81772,59932,41452,26332,14572,6172,1132,(-548),1132,(-365),1315,0,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[328732,283372,241372,202732,167452,135532,106972,81772,59932,41452,26332,14572,6172,1132,(-548),1132,(-365),1315,0,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,792,(-888),792,(-380),37910],#[0,792,(-380),1300,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,792,(-888),792,(-380),37910],#[0,0,0,0,0,0,0],#[0,1680,508,2188,1017,2067,129],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[32],#[(-1139),33,(-759),920,(-760),412,(-1268)],#[(-251),921,(-759),921,128,1300,(-380),792,(-888),792,0,1680,6720],#[(-251),921,(-759),921,128,1300,(-380),792,(-888),792,0,1680,6720,15120,26880,42000,60480,82320,107520],#[60229,41749,26629,14869,6469,1429,(-251),921,(-759),921,128,1300,(-380),792,(-888),792,0,1680,6720,15120,26880,42000,60480,82320,107520],#[203409,168129,136209,107649,82449,60609,42129,27009,15249,6849,1809,129,1809,1017,2188,508,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920],#[430209,378129,329409,284049,242049,203409,168129,136209,107649,82449,60609,42129,27009,15249,6849,1809,129,1809,1017,2188,508,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,10340,10080,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,13543,0,0,0,0,0,0,11603,0,0,0,0,0,0,17356,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,14280⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,873,1452,2522,2905,29466],#[0,0,1452,2032,4552,0,0],#[0,580,840000,0,0,0,0],G7R.r27,#[0,2520,4369,3972,4552,8219,6005],#[0,0,0,0,0,0,0],#[0,0,873,1452,2522,2905,29466]]
def a7v0Reserve : Array (Array ℤ) := #[#[10941],#[11522,10942,10069,9489,8616,8036,5517],#[32170,19570,12010,9490,8910,8037,7457,6584,6004,3485,2905,2032,1452],#[49230,31590,18990,11430,8910,8527,7457,6877,6004,5424,2905,2522,1452,873,0,2520,10080,22680,40320],#[49230,31590,18990,11430,8910,8527,7457,6877,6004,5424,2905,2522,1452,873,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[233586,190746,152946,120186,92466,65905,43225,25585,12985,5425,2905,2522,1452,873,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[596466,523386,455346,392346,334386,281466,233586,190746,152946,120186,92466,65905,43225,25585,12985,5425,2905,2522,1452,873,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,203,(-190),(-285),(-380),25310],#[0,0,0,(-95),(-190),0,(-380)],#[0,0,0,0,0,0,(-190)],G7R.r31,#[0,(-95),(-190),(-285),(-213),(-475),(-570)],#[0,0,0,0,0,0,0],#[0,0,203,(-190),(-285),(-380),25310]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-1140)],#[(-1235),(-1140),(-1045),(-950),(-855),(-760),(-665)],#[21540,8940,1380,(-1140),(-1045),(-950),(-855),(-760),(-665),(-570),(-475),(-380),(-285)],#[186020,148220,115460,87740,62050,39370,21730,9130,1570,(-950),(-855),(-760),(-665),(-570),(-475),(-380),(-285),(-190),(-95)],#[228860,186020,148220,115460,87740,62050,39370,21730,9130,1570,(-950),(-855),(-760),(-665),(-570),(-475),(-380),(-285),(-190),(-95),0,2520,10080,22680,40320],#[592310,519230,451190,388190,330230,277310,229430,186590,148790,116030,88310,62620,39940,22300,9700,2140,(-380),(-285),(-190),203,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[592310,519230,451190,388190,330230,277310,229430,186590,148790,116030,88310,62620,39940,22300,9700,2140,(-380),(-285),(-190),203,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,2977,4651,0,0,0,0,0,0,0,6331,0,(-2707),0,0,0,0,0,6288,(-5827),0,0,0,0,0,1828,(-7490),0,0,0,0,0,5501,0,(-6487),0,0,0,(-1129),0,0,0,(-6741),(-7047),(-698),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,(-787),0,0,0,0,0,0,0,0,0,(-12141),(-7118),(-7490),0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2260,0,0,0,0,0,0,(-787),0,0,0,0,0,0,0,0,0,(-12141),(-7118),(-7490),0,0],G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,(-6597)⟩
def g9Rent : Array (Array ℤ) := #[G7R.r24,G7R.r0,G7R.r24,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,9165⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,6720,4183,0,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,8400⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,1919,1659,3568,2713,33474],#[0,0,1054,2973,2713,17455,3767],#[0,1919,3573,2973,3391,4632,3776],#[0,0,1659,0,2713,0,0]]
def a11v0Reserve : Array (Array ℤ) := #[#[8398],#[7543,8399,6480,6740,4830,5686,3767],#[23289,10689,6489,7345,5435,5686,3776,4632,2713,2973,1659,1919,0],#[271513,208513,153913,107713,69913,40513,19513,6913,2713,5859,1659,4200,0,4200,16800,37800,67200,105000,151200],G7R.r14]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,1441,208,953,(-380),29510],#[0,0,208,953,(-966),476,(-757)],#[0,1441,(-478),267,7,476,(-1443)],#[0,0,0,0,208,0,(-966)]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-491)],#[(-2410),(-491),(-1932),(-699),(-1444),475,(-966)],#[(-2409),(-490),(-1235),(-699),(-1444),475,(-966),267,(-478),1441,0,4200,16800],#[150234,104034,66234,36834,15834,3234,(-966),3234,208,4200,0,4200,16800,37800,67200,105000,151200,205800,268800],G7R.r14]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2067),(-387),0,0,0,579,1293,0,1293,199,0,0,(-1362),0,0,0,(-1741),36549,0,2228,1293,0,1293,1848,0,0,0,2814,(-99),2326,0,0,0,0,0,39063,0,0,0],#[0,0,0,2425,7205,0,0,0,478,7560,0,7072,485,0,10771,8038,0,0,0,7658,10668,5131,0,0,0,0,0,3688,10588,9687,0,0,0,9307,14481,0,3191,10273,0,9785,2225,0,0,0,13779,6202,15656,0,0],#[0,0,0,(-935),485,0,0,0,478,0,0,0,485,0,4051,0,0,0,0,0,3948,1771,0,0,0,0,0,328,3868,0,0,0,0,0,7761,0,3191,0,0,0,2225,0,0,0,7059,2842,8936,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,3518⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,103805,98599,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100800,0,0,0,0,0,0,103320,0,0,0,0,0,0,101513,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r15,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,113400⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6303,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3940,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-273),3087,(-273),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-273),3087,(-273),0,0],G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,6447⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3848),(-488),0,0,0,478,(-3848),0,(-3848),98,0,0,(-3143),0,0,0,(-3522),0,0,2127,(-3848),0,(-3848),1747,0,0,0,2713,(-1880),2225,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,573,2615,8847,2127,580,0,0,3093,0,0,0,2713,0,6906,9552,0,0,0,9173,5463,0,4742,0,0,0,4362,0,0,3285,5328,10815,4840,2320,0,0,0,0,7976,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,4840⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2168),(-488),0,0,0,478,1192,0,1192,98,0,0,(-1463),0,0,0,(-1842),0,0,2127,1192,0,1192,1747,0,0,0,2713,(-200),2225,0,0,0,0,0,0,0,0,0],#[0,0,0,2425,7205,0,0,0,478,7560,15472,7072,485,0,10771,8038,0,0,0,7658,0,5131,16177,0,0,0,15798,3688,10588,9687,0,0,0,9307,0,0,3191,10273,17440,9785,2225,0,0,0,0,6202,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,9785⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r21,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,35435,32054,0,0,0,0,0,0,0,0,0,33600,0,0,0,0,0,34254,0,0,0,0,0,0,35435,31759,0,0,0,0,0,36409,0,0,0,0,0,28337,0,0,0,33687,35444,36737,0,0],#[0,0,0,0,3051,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4979,0,0,0,0,0,0,0,0,0,0,0,0,0,3137,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,36737⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-9240),(-8048),(-9728),3845,0,0,(-8762),0,0,0,(-9142),0,0,(-7343),0,0,0,(-7722),0,0,(-7113),0,0,0,(-7493),0,0,6551,(-6527),(-6080),(-7015),5585,0,0,0,0,0,0,0,0],#[0,0,0,(-935),485,0,0,0,478,17640,0,17152,485,0,4051,18118,0,0,0,17738,3948,1771,0,0,0,0,0,328,3868,19767,0,0,0,19387,7761,0,3191,20353,0,19865,2225,0,0,0,7059,2842,8936,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,2225⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,some a11v0,some a11v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,none,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[384064,404224,410944,445249,416776,526731,428491,514978,481111,533034,425337,879060,415597,665460,597085,607664,407096,889980,415496,900900,2302198,598140,423056,1519560,416776,473456,481111,6541288,384064,1075620,384064,607664,516659,460111,542655,1534680,384064,473456,500336,1031940,384064,1549800,384064,668336,933660,500336,384064,1701000,428491] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-5684068),(-8936),(-59010),(-8451),0,0,0,(-106738),(-236996),(-274864),(-237484),(-106731),(-1484068),(-4885),(-236518),(-342904),(-363484),(-342904),(-236898),(-4988),(-56305),(-274158),(-363484),(-384064),(-363484),(-274538),(-57748),(-5068),(-234869),(-342904),(-363484),(-342904),(-235249),(-1175),0,(-104025),(-234283),(-272896),(-234771),(-104991),0,0,0,(-1877),(-55234),0,0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenReverseThirdLastChildFiveCharts
theorem toBranch102 (q:Equiv.Perm Cell) (hc:q 43∈([2,4,20,34]:List Cell)) (before:∀j,q j∈GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed j) : ∀j,q j∈GridPrices.ActualWholeThirdDirectGroup102Terminal.allowed j := by
 have incl : ∀ (i s:Cell),s∈GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed i → (i=43 → s∈([2,4,20,34]:List Cell)) → s∈GridPrices.ActualWholeThirdDirectGroup102Terminal.allowed i := by decide +kernel
 intro j
 apply incl j (q j) (before j)
 intro eq
 simpa only [eq] using hc
end SevenReverseThirdLastChildFiveCharts

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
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
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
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
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup102Terminal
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
end ActualWholeThirdDirectGroup102Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,12,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,4,12,20,27,34],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[2,3,4,11,12,14,21,28,29,33,36,37,39,40,45],[28,36,44,45],[43],[2,3,4,20,27,34],[14,21,28],[20,27,34,44,45,46],[35],[41],[4,13,20],[2,3,4,14,20,27,28,34,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[1,2,4,13,20,27,34],[5],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[2,3,4,8,9,10,11,12,14,15,19,21,22,26,27,28,29,33,36,37,38,39,40,45],[7],[42],[14,46],[47],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,4,6,7,8,4,9,4,10,11,12,2,13,2,14,15,16,17,18,4,19,7,20,0,21,0,12,6,22,6,23,0,24,6,25,0,26,0,27,28,19,0,29,4]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1,2,3,4],[0,1,2,3,4,5,6],[4,5,6],[6],[0,2,3,4],[2,3,4,6],[5],[0,1,2],[0,2,3,4,5,6],[0],[1],[2,6],[2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3],[4,6],[1,2,4,6],[0,4]]
def viewRow : Array ℕ := #[0,1,1,2,2,3,2,4,4,5,2,6,2,7,0,8,1,9,1,9,10,11,1,6,2,4,4,3,0,12,0,8,4,4,4,12,0,4,4,13,0,6,0,14,6,4,0,12,2,0,1,1,2,2,15,2,4,16,17,2,13,2,8,12,8,1,12,1,6,18,11,1,6,2,4,16,19,0,9,0,8,4,4,4,6,0,4,4,12,0,12,0,20,9,4,0,12,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 632*((u:ℤ)-3),fun k u => 0+(-632)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,583,1826,(-479),(-618),13273],#[0,180,(-660),(-479),(-1319),(-1139),(-1979)],#[0,0,0,0,0,0,0],#[0,0,0,180,(-660),0,(-1319)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r27,#[0,0,0,180,(-660),0,(-1319)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,(-1319)],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[(-3118)],#[(-3958),(-3118),(-3299),(-2459),(-2639),(-1799),(-1980)],#[(-3957),(-3117),(-3298),(-2458),(-2639),(-1799),(-1979),(-1139),(-1320),(-480),(-660),180,0],#[26283,17043,9483,3603,(-597),(-3117),(-3957),(-3117),(-3298),(-2458),(-2639),(-1799),(-1979),(-1139),(-1320),(-480),(-660),180,0],#[118322,99002,81362,65402,51122,38522,27602,18362,10802,4922,722,(-1798),(-2638),(-1798),(-1979),(-1139),(-1319),(-479),(-660),180,0,840,3360,7560,13440],#[240122,212402,186362,162002,139322,118322,99002,81362,65402,51122,38522,27602,18362,10802,4922,722,(-1798),(-2638),(-1798),(-1979),(-1139),(-1319),(-479),(-660),180,0,840,3360,7560,13440,21000],#[441722,403922,367802,333362,300602,269522,240122,212402,186362,162002,139322,118322,99002,81362,65402,51122,38522,27602,18362,10802,4922,722,(-1798),(-2638),(-1798),(-1979),(-1139),(-1319),(-479),(-660),180,0,840,3360,7560,13440,21000],#[441722,403922,367802,333362,300602,269522,240122,212402,186362,162002,139322,118322,99002,81362,65402,51122,38522,27602,18362,10802,4922,722,(-1798),(-2638),(-1798),(-1979),(-1139),(-1319),(-479),(-660),180,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640],#[705121,657241,611041,566521,523681,482521,443041,405241,369121,334681,301921,270841,241441,213721,187681,163321,140641,119641,100321,82681,66721,52441,39841,28921,19681,12121,6241,2041,(-479),(-1319),(-479),2041,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000],#[705121,657241,611041,566521,523681,482521,443041,405241,369121,334681,301921,270841,241441,213721,187681,163321,140641,119641,100321,82681,66721,52441,39841,28921,19681,12121,6241,2041,(-479),(-1319),(-479),2041,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440],#[754681,705121,657241,611041,566521,523681,482521,443041,405241,369121,334681,301921,270841,241441,213721,187681,163321,140641,119641,100321,82681,66721,52441,39841,28921,19681,12121,6241,2041,(-479),(-1319),(-479),2041,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840],G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,771,3707,2492,2541,20625],#[0,882,1722,2492,1652,2534,3374],#[0,0,0,0,0,0,0],#[0,0,0,882,1722,0,1652],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r31,#[0,0,0,882,1722,0,1652],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,1652,0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[5796],#[4956,5796,5026,4144,3304,4144,3374],#[4956,5796,5026,4144,3304,4144,3374,2492,1652,2492,1722,840,0],#[5796,4956,5796,5026,4144,3304,4144,3374,2492,1652,2492,1722,840,0,840,3360,7560,13440,21000],#[44464,33544,24304,16744,10864,6664,4144,3304,4144,3374,2492,1652,2492,1722,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[145264,124264,104944,87304,71344,57064,44464,33544,24304,16744,10864,6664,4144,3304,4144,3374,2492,1652,2492,1722,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[306544,275464,246064,218344,192304,167944,145264,124264,104944,87304,71344,57064,44464,33544,24304,16744,10864,6664,4144,3304,4144,3374,2492,1652,2492,1722,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[339304,306544,275464,246064,218344,192304,167944,145264,124264,104944,87304,71344,57064,44464,33544,24304,16744,10864,6664,4144,3304,4144,3374,2492,1652,2492,1722,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[569492,526652,485492,446012,408212,372092,337652,304892,273812,244412,216692,190652,166292,143612,122612,103292,85652,69692,55412,42812,31892,22652,15092,9212,5012,2492,1652,2492,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[861812,808892,757652,708092,660212,614012,569492,526652,485492,446012,408212,372092,337652,304892,273812,244412,216692,190652,166292,143612,122612,103292,85652,69692,55412,42812,31892,22652,15092,9212,5012,2492,1652,2492,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[861812,808892,757652,708092,660212,614012,569492,526652,485492,446012,408212,372092,337652,304892,273812,244412,216692,190652,166292,143612,122612,103292,85652,69692,55412,42812,31892,22652,15092,9212,5012,2492,1652,2492,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,0,(-1458),(-417),(-2312),36780],#[0,0,0,0,0,0,(-1458)],#[0,0,0,4401,(-1062),0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-1458),(-417),(-2312),36780],#[0,0,0,0,0,0,0],#[0,396,(-1062),(-1062),(-2520),(-1472),(-3978)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-3978)],#[(-5436),(-3978),(-3978),(-2520),(-2916),(-1458),(-1458)],#[(-7352),(-5672),(-6498),(-5040),(-5436),(-3978),(-3978),(-2520),(-2520),(-1062),(-1458),0,0],#[20590,8830,430,(-4610),(-6290),(-4610),(-5436),(-3978),(-3978),(-2520),(-2520),(-1062),(-1458),0,0,1680,6720,15120,26880],#[129790,101230,76030,54190,35710,20590,8830,430,(-4610),(-6290),(-4610),(-5436),(-3978),(-3978),(-2520),(-2520),(-1062),(-1458),0,0,1680,6720,15120,26880,42000],#[325302,279942,237942,199302,164022,132102,103542,78342,56502,38022,22902,11142,2742,(-2298),(-3978),(-2298),(-2520),(-1062),(-1062),396,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[325302,279942,237942,199302,164022,132102,103542,78342,56502,38022,22902,11142,2742,(-2298),(-3978),(-2298),(-2520),(-1062),(-1062),396,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,2527,2117,3797,4235,45825],#[0,1680,2117,4853,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,2527,2117,3797,4235,45825],#[0,0,0,0,0,0,0],#[0,1680,2117,3797,4235,5915,6352],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[10148],#[10586,10149,8469,8031,6351,5914,4234],#[10587,10149,8469,8032,6352,5914,4234,3797,2117,1680,0,1680,6720],#[10587,10149,8469,8032,6352,5914,4234,3797,2117,1680,0,1680,6720,15120,26880,42000,60480,82320,107520],#[71067,52587,37467,25707,17307,12267,10587,10149,8469,8032,6352,5914,4234,3797,2117,1680,0,1680,6720,15120,26880,42000,60480,82320,107520],#[209632,174352,142432,113872,88672,66832,48352,33232,21472,13072,8032,6352,5915,4235,3797,2117,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920],#[436432,384352,335632,290272,248272,209632,174352,142432,113872,88672,66832,48352,33232,21472,13072,8032,6352,5915,4235,3797,2117,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,9872,10080,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,11135,0,0,0,0,0,0,16175,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,14280⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,2312,1034,1250,1465,27956],#[0,0,430,646,3166,0,0],#[0,215,840000,0,0,0,0],G7R.r27,#[0,2520,2735,2950,3166,3985,4200],#[0,0,0,0,0,0,0],#[0,0,2312,1034,1250,1465,27956]]
def a7v0Reserve : Array (Array ℤ) := #[#[6310],#[6526,6310,5492,5276,5060,4845,2326],#[28560,15960,8400,5880,5665,4846,4630,4415,4199,1680,1465,1249,1034],#[45985,28345,15745,8185,5665,5450,4631,4415,4200,3984,1465,1250,1034,2312,0,2520,10080,22680,40320],#[45985,28345,15745,8185,5665,5450,4631,4415,4200,3984,1465,1250,1034,2312,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[232076,189236,151436,118676,90956,64465,41785,24145,11545,3985,1465,1250,1034,2312,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[594956,521876,453836,390836,332876,279956,232076,189236,151436,118676,90956,64465,41785,24145,11545,3985,1465,1250,1034,2312,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,417,833,2138,2541,33225],#[0,0,0,417,833,0,1666],#[0,0,0,0,0,0,833],G7R.r31,#[0,5498,1708,2124,2541,2957,3374],#[0,0,0,0,0,0,0],#[0,0,417,833,2138,2541,33225]]
def a7v1Reserve : Array (Array ℤ) := #[#[5873],#[6289,5873,5456,5040,4623,3332,2916],#[29428,16828,9268,6748,6331,5040,4623,4207,3790,3374,2957,1666,1250],#[197879,160079,127319,96635,68915,46235,28595,15995,8435,5915,5498,4207,3790,3374,2957,2541,2124,833,417],#[240719,197879,160079,127319,96635,68915,46235,28595,15995,8435,5915,5498,4207,3790,3374,2957,2541,2124,833,417,0,2520,10080,22680,40320],#[600225,527145,459105,396105,338145,285225,237345,194505,156705,123945,93261,65541,42861,25221,12621,5061,2541,2138,833,417,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[600225,527145,459105,396105,338145,285225,237345,194505,156705,123945,93261,65541,42861,25221,12621,5061,2541,2138,833,417,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,1340,3020,0,0,0,1888,0,0,0,5949,0,264,0,0,0,0,0,6581,(-555),0,0,0,0,0,4096,(-139),0,0,0,0,0,9976,0,3422,0,0,0,2846,0,0,0,5762,1007,10573,0,0],G7R.r32,G7R.r0,G7R.r32,G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,4936⟩
def g9Rent : Array (Array ℤ) := #[G7R.r22,G7R.r0,G7R.r22,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,3957⟩
def g10Rent : Array (Array ℤ) := #[G7R.r20,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,8400⟩
def g11Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,1270,1722,0,0,0,(-187),6310,0,6310,2353,0,0,(-2305),0,0,0,1930,35120,0,(-1250),6310,0,6310,1291,0,0,0,(-618),(-1041),1104,0,0,0,0,0,29650,0,0,0],#[0,0,0,4200,6345,0,0,0,0,0,0,0,0,0,31483,0,0,0,0,0,7609,0,0,0,0,0,0,5491,80820,0,0,0,0,0,1291,0,0,0,0,0,5283,0,0,0,1465,2950,3186,0,0],#[0,0,0,2145,2353,0,0,0,2527,0,0,0,5713,0,(-187),0,0,0,0,0,5713,(-826),0,0,0,0,0,3409,(-1250),0,0,0,0,0,8449,0,2742,0,0,0,1291,0,0,0,4450,(-167),7928,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1291,0,0]]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,6594⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,1027,3159,0,0,0,1250,2707,0,2707,3790,0,0,(-2548),0,0,0,1687,43277,0,187,2707,0,2707,2728,0,0,0,819,(-1284),2541,0,0,0,0,0,37807,0,0,0],#[0,0,0,4617,10497,0,0,0,(-1305),6255,0,7977,4408,0,5429,6067,0,0,0,8608,15120,(-250),0,0,0,0,0,7775,4367,5005,0,0,0,7546,17855,0,(-1090),5637,0,7359,(-14),0,0,0,11330,2305,16071,0,0],#[0,0,0,2520,4408,0,0,0,1222,0,0,0,4408,0,1867,0,0,0,0,0,7768,(-451),0,0,0,0,0,3783,805,0,0,0,0,0,10503,0,1437,0,0,0,(-14),0,0,0,6505,208,9983,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,2693⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,102057,97440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100800,0,0,0,0,0,0,103320,0,0,0,0,0,0,100800,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r15,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,113400⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g16Rent : Array (Array ℤ) := #[G7R.r38,G7R.r38,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,9060⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2090),1722,0,0,0,(-187),(-3770),0,(-3770),2353,0,0,(-5665),0,0,0,(-1430),0,0,(-1250),(-3770),0,(-3770),1291,0,0,0,(-618),(-4401),1104,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-1305),1215,9205,2937,4408,0,0,1027,0,0,0,3568,0,1430,5630,0,0,0,9865,9455,0,(-35),0,0,0,2506,0,0,(-1090),597,6894,2319,(-14),0,0,0,0,3985,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,2318⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-410),1722,0,0,0,(-187),1270,0,1270,2353,0,0,(-3985),0,0,0,250,0,0,(-1250),1270,0,1270,1291,0,0,0,(-618),(-2721),1104,0,0,0,0,0,0,0,0,0],#[0,0,0,5922,11802,0,0,0,0,7560,17230,9282,5713,0,6734,7373,0,0,0,9913,0,1055,13655,0,0,0,17890,9080,5672,6310,0,0,0,8851,0,0,215,6942,14919,8664,1291,0,0,0,0,3610,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,8663⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r21,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,2950,(-3395),0,0,0,0,0,0,0,0,0,(-33600),0,0,0,0,0,(-35),0,0,0,0,0,0,4818,(-84000),0,0,0,0,0,9018,0,0,0,0,0,7317,0,0,0,2319,1888,5339,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9018,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,9018⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-9053),(-6102),(-7331),9261,0,0,(-9240),0,0,0,(-6699),0,0,(-9677),0,0,0,(-5443),0,0,(-10302),0,0,0,(-7761),0,0,3763,(-9670),(-8414),(-7949),4839,0,0,0,0,0,0,0,0],#[0,0,0,2562,5082,0,0,0,0,17640,0,19362,5713,0,14,17453,0,0,0,19993,9705,(-2305),0,0,0,0,0,5720,(-1048),16390,0,0,0,18931,12440,0,215,17022,0,18744,1291,0,0,0,5915,250,10656,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,1291⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,some g11,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[387489,407649,415001,444971,421527,526271,434100,520231,481119,538904,427400,877796,420437,664232,602730,613387,410600,888084,419000,900900,2302864,568909,426748,1521456,421527,475655,481119,6539400,387489,1076884,387489,613387,518545,462215,547534,1536576,387489,476960,503799,1031940,387489,1547904,387489,671825,934924,503840,387489,1699104,434100] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-5682180),(-10309),(-59018),(-7358),0,0,0,(-110720),(-240500),(-276610),(-238778),(-105007),(-1482180),(-12425),(-240687),(-346329),(-366909),(-346329),(-238147),(-2735),(-63885),(-280185),(-366909),(-387489),(-366909),(-275950),(-55860),(-13488),(-241750),(-346329),(-366909),(-346329),(-239209),0,0,(-110504),(-241118),(-278921),(-239396),(-109429),0,0,0,(-6525),(-61329),(-1783),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenReverseThirdLastChildFiveCharts
theorem toBranch103 (q:Equiv.Perm Cell) (hc:q 43∈([14,46]:List Cell)) (before:∀j,q j∈GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed j) : ∀j,q j∈GridPrices.ActualWholeThirdDirectGroup103Terminal.allowed j := by
 have incl : ∀ (i s:Cell),s∈GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed i → (i=43 → s∈([14,46]:List Cell)) → s∈GridPrices.ActualWholeThirdDirectGroup103Terminal.allowed i := by decide +kernel
 intro j
 apply incl j (q j) (before j)
 intro eq
 simpa only [eq] using hc
end SevenReverseThirdLastChildFiveCharts

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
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
  · exact straightPriceReceipt 420 3 proj true (-632) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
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
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWholeThirdDirectGroup103Terminal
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
end ActualWholeThirdDirectGroup103Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenReverseThirdLastChildFiveCharts
theorem close0 (q:Equiv.Perm Cell) (no1:q 43≠1) (no28:q 43≠28) (high:57192 < trueScore q) (raw:∀i,q i∈GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed i) : False := by
 have exactSeats : GridPrices.ActualWholeThirdDirectGroup0Terminal.allowed 43=([1,2,4,13,14,20,28,34,44,46]:List Cell):=by decide +kernel
 have hc:=raw 43
 rw [exactSeats] at hc
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
 rcases hc with c1|c2|c4|c13|c14|c20|c28|c34|c44|c46
 · exact no1 c1
 · exact (not_le_of_gt high) (GridPrices.ActualWholeThirdDirectGroup102Terminal.capOnEveryMatchingGrid q (toBranch102 q (by rw [c2];decide) raw))
 · exact (not_le_of_gt high) (GridPrices.ActualWholeThirdDirectGroup102Terminal.capOnEveryMatchingGrid q (toBranch102 q (by rw [c4];decide) raw))
 · exact (not_le_of_gt high) (GridPrices.ActualWholeThirdDirectGroup101Terminal.capOnEveryMatchingGrid q (toBranch101 q (by rw [c13];decide) raw))
 · exact (not_le_of_gt high) (GridPrices.ActualWholeThirdDirectGroup103Terminal.capOnEveryMatchingGrid q (toBranch103 q (by rw [c14];decide) raw))
 · exact (not_le_of_gt high) (GridPrices.ActualWholeThirdDirectGroup102Terminal.capOnEveryMatchingGrid q (toBranch102 q (by rw [c20];decide) raw))
 · exact no28 c28
 · exact (not_le_of_gt high) (GridPrices.ActualWholeThirdDirectGroup102Terminal.capOnEveryMatchingGrid q (toBranch102 q (by rw [c34];decide) raw))
 · exact (not_le_of_gt high) (GridPrices.ActualWholeThirdDirectGroup100Terminal.capOnEveryMatchingGrid q (toBranch100 q c44 raw))
 · exact (not_le_of_gt high) (GridPrices.ActualWholeThirdDirectGroup103Terminal.capOnEveryMatchingGrid q (toBranch103 q (by rw [c46];decide) raw))
theorem finish : ActualThirdLastChild := by
 apply receiver
 intro q a47 a23 a35 a41 a11 a17 a44 a19 a29 a39 a20 no1 no28
 have h21:q 20∈([5,13,4,20,12]:List Cell):=by rw [a20];decide
 by_contra ng
 have high:57192 < trueScore q:=lt_of_not_ge ng
 exact close0 q no1 no28 high (GridPrices.ActualWholeThirdDirectGroup0First.coversEveryPhysicalBoard q (enter q a47 a23 a35 a41 a11 a17 a44 a19 a29 a39 h21) high)
end SevenReverseThirdLastChildFiveCharts

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := SevenReverseThirdLastChildFiveCharts.finish
