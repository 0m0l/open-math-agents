import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
open scoped BigOperators
open Finset
/- Complete the second child of the forward-order first refinement in the winning seven-grid branch. Its fifteen fixed numbered tiles define the first seat menu. A board above the target must lie in the proved smaller menu, where an independent second integer price proves the bound. Each transition and the final bound are certified by integral assignment prices and the actual divisor moments, with no numerical optimizer used by Lean. The centered divisor identity and ancestral case splits are due to thehalvo, sbkoth and meishijin10086. -/

namespace G7R
def r0 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r1 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]
def r2 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000]
def r3 : Array ℤ := #[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]
def r4 : Array ℤ := #[1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080]
def r5 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]
def r6 : Array ℤ := #[971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840]
def r7 : Array ℤ := #[1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240]
def r8 : Array ℤ := #[971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000]
def r9 : Array ℤ := #[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880]
def r10 : Array ℤ := #[1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120]
def r11 : Array ℤ := #[706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240]
def r12 : Array ℤ := #[971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640]
def r13 : Array ℤ := #[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]
def r14 : Array ℤ := #[0,0,0,58918,49337,0,0,0,69815,123077,144532,121828,68092,0,0,124715,201936,241416,201462,122991,53760,57783,143312,238033,277513,237558,142507,58918,0,120503,196873,236353,196398,118780,0,0,66767,120052,141742,118803,65043,0,0,0,53038,58918,53038,0,0]
def r15 : Array ℤ := #[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]
def r16 : Array ℤ := #[0,0,0,21321,25655,0,0,0,18029,28085,36100,27311,17255,0,0,27834,61850,87890,61850,27060,27080,22266,36100,87615,113655,87615,36244,21906,0,28136,61300,87340,61300,27362,0,0,17805,27885,36135,27111,17031,0,0,0,30016,22456,30490,0,0]
def r17 : Array ℤ := #[0,0,0,42118,22457,0,0,0,76535,106277,110932,78148,21052,0,0,119920,175056,197736,147702,65871,0,63663,128437,206358,230473,180438,82027,1798,0,92783,159073,191238,142638,61660,0,0,28967,72172,90502,70923,18003,0,0,0,0,2520,0,0,0]
def r18 : Array ℤ := #[0,0,0,18801,18480,0,0,0,12989,15485,20980,12576,0,0,0,15234,41690,65210,41690,7285,7694,19746,20980,64935,88455,64935,18989,0,0,12851,41140,64660,41140,14762,0,0,0,7560,18330,14511,0,0,0,0,10080,0,8419,0,0]
def r19 : Array ℤ := #[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]
def r20 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,(-1833),(-993),0,0,0,687,0,0,0,(-1985),0,0,(-993),0,0,0,(-382),28865,0,1527,0,0,0,(-1145),0,0,0,535,(-305),(-1145),0,0,0,0,0,31538,0,0,0]
def r21 : Array ℤ := #[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]
def r22 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5575,0,0,0,0,0,0,0,0,1527,0,0,0,(-1145),0,0,0,0,7102,0,0,0]
def r23 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8247,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7407,11607,14356,0,0]
def r24 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,993,4353,993,0,0]
def r25 : Array ℤ := #[0,(-840),(-1680),(-2496),(-3336),(-4176),(-5016)]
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

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
def permittedChairs : Array (List Cell) := #[[2,3,4,8,9,10,11,12,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,36,37,38,39,40,44,45,46],[28],[35],[43],[47],[5],[34],[48],[41],[13],[6],[1],[42],[14],[7],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,0,0,3,0,4,5,6,0,7,0,0,0,8,0,9,0,0,0,0,0,10,0,0,0,11,0,12,0,13,14,0,0,15,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[4],[5],[6],[0],[1],[2]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,0,0,3,0,3,4,1,0,3,0,0,0,2,0,5,0,0,0,0,0,4,0,0,0,4,0,3,0,6,5,0,0,4,0,0,0,0,0,0,0,0,0,0,4,0,4,0,0,0,0,0,5,0,2,2,3,0,3,0,0,0,3,0,3,0,0,0,0,0,3,0,0,0,5,0,4,0,4,4,0,0,4,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 275*((u:ℤ)-3),fun k u => 0+(-275)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,(-840),(-1656),(-2496),(-804),59,19265],G7R.r25,#[0,0,0,0,0,0,0],G7R.r25,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r25,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[(-10032)],#[(-10032),(-9192),(-8376),(-7536),(-6696),(-5856),(-5040)],#[(-10032),(-9192),(-8352),(-7512),(-6696),(-5856),(-5016),(-4176),(-3360),(-2520),(-1680),(-840),0],#[10968,3408,(-2472),(-6672),(-9192),(-10032),(-9192),(-8352),(-7512),(-6696),(-5856),(-5016),(-4176),(-3360),(-2520),(-1680),(-840),0,840],#[96624,78984,63024,48744,36144,25224,15984,8424,2544,(-1656),(-4176),(-5016),(-4176),(-3336),(-2496),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160],#[237744,210024,183984,159624,136944,115944,96624,78984,63024,48744,36144,25224,15984,8424,2544,(-1656),(-4176),(-5016),(-4176),(-3336),(-2496),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160],#[439344,401544,365424,330984,298224,267144,237744,210024,183984,159624,136944,115944,96624,78984,63024,48744,36144,25224,15984,8424,2544,(-1656),(-4176),(-5016),(-4176),(-3336),(-2496),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160],#[653544,607344,562824,519984,478824,439344,401544,365424,330984,298224,267144,237744,210024,183984,159624,136944,115944,96624,78984,63024,48744,36144,25224,15984,8424,2544,(-1656),(-4176),(-5016),(-4176),(-3336),(-2496),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760],G7R.r12,G7R.r8,G7R.r6,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,(-840),(-1680),(-2520),(-2454),(-1614),17867],#[0,(-251),(-1680),(-2520),(-3360),(-4200),(-5040)],#[0,0,0,0,0,0,0],#[0,(-840),(-1680),(-2520),(-3360),(-4200),(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-840),(-1680),(-2520),(-3360),(-4200),(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-10080)],#[(-10080),(-9240),(-8400),(-7560),(-6720),(-5880),(-5040)],#[(-10080),(-9240),(-8400),(-7560),(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0],#[(-10080),(-9240),(-8400),(-7560),(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240],#[25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[439320,401520,365400,330960,298200,267120,237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],G7R.r11,G7R.r7,G7R.r5,G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,(-1461),219,(-1241),829,(-326),40870],#[0,0,0,0,0,0,0],#[0,1680,915,2595,1135,2815,1354],#[0,0,0,0,0,0,0],#[0,(-1461),219,(-1241),829,(-326),40870],#[0,0,0,0,0,0,0],#[0,3074,915,2595,1135,2815,1354],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[1466],#[1467,2927,1247,2708,1028,1793,113],#[9102,4062,2382,3147,1467,2927,1247,2708,1028,1793,113,1573,(-107)],#[108548,83348,61508,43028,27908,16148,7748,2708,1028,1793,113,1573,(-107),1354,(-326),439,(-1241),219,(-1461)],#[326144,284144,242948,204308,169028,137108,108548,83348,61508,43028,27908,16148,7748,2708,1028,1793,113,1573,(-107),1354,(-326),439,(-1241),219,(-1461)],#[607834,545674,486874,431434,379354,330634,285274,243274,204634,169354,137434,108874,83674,61834,43354,28234,16474,8074,3034,1354,2815,1135,2595,915,1680,0,1680,6720,15120,26880,42000],#[673354,607834,545674,486874,431434,379354,330634,285274,243274,204634,169354,137434,108874,83674,61834,43354,28234,16474,8074,3034,1354,2815,1135,2595,915,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r4,G7R.r10,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,(-400),1165,(-731),1165,(-256),40005],#[0,0,0,0,0,0,0],#[0,1680,475,2155,949,2629,1424],#[0,0,0,0,0,0,0],#[0,(-400),1165,(-731),1165,(-256),40005],#[0,0,0,0,0,0,0],#[0,1680,475,2155,949,2629,1424],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[2116],#[2117,3322,1642,2847,1167,2373,693],#[2117,3322,1642,2847,1167,2373,693,1898,218,1424,(-256),949,(-731)],#[28048,16288,7888,2848,1168,2373,693,1898,218,1424,(-256),949,(-731),475,(-400),0,1680,6720,15120],#[137248,108688,83488,61648,43168,28048,16288,7888,2848,1168,2373,693,1898,218,1424,(-256),949,(-731),475,(-400),0,1680,6720,15120,26880],#[330704,285344,243344,204704,169424,137504,108944,83744,61904,43424,28304,16544,8144,3104,1424,2629,949,2155,475,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[673424,607904,545744,486944,431504,379424,330704,285344,243344,204704,169424,137504,108944,83744,61904,43424,28304,16544,8144,3104,1424,2629,949,2155,475,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r4,G7R.r9,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Bonuses : Array (Array ℤ) := #[#[0,0,0,2386,0,0,0,0,14214,30991,39005,23496,0,0,0,39139,79875,105915,73155,24925,4785,28531,55805,114040,140080,107320,42509,8011,0,49521,89405,115445,82685,35307,0,0,34150,50950,59200,43456,19936,0,0,0,41321,33761,35076,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6Credit (i v : Cell) : ℤ := ((g6Bonuses[(i.val+1)/6-1]?.getD #[])[v.val]?).getD 0
def g6Rent : Array (Array ℤ) := #[#[0,0,0,6586,6720,0,0,0,7494,30151,42365,29376,6720,0,0,29899,76515,106755,76515,29125,8145,7531,42365,106480,136720,106480,42509,7171,0,30201,75965,106205,75965,29427,0,0,7270,29950,42400,29176,6496,0,0,0,11081,7721,11556,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,7560⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,711,852,993,1704,1846,30442],#[0,711,852,993,1704,1846,1987],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,711,852,993,33742,1846,1987],#[0,0,0,0,0,0,0],#[0,711,852,993,1704,1846,30442]]
def a7v0Reserve : Array (Array ℤ) := #[#[3690],#[3690,2979,2838,2697,1986,1845,1704],#[3691,2980,2839,2697,1986,1845,1704,993,852,711,0,2520,10080],#[3691,2980,2839,2697,1986,1845,1704,993,852,711,0,2520,10080,22680,40320,63000,90720,123480,161280],#[44153,26513,13913,6353,3833,3691,2980,2839,2697,1986,1845,1704,993,852,711,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[234562,191722,153922,121162,92566,64846,42166,24526,11926,4366,1846,1704,993,852,711,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[597442,524362,456322,393322,335362,282442,234562,191722,153922,121162,92566,64846,42166,24526,11926,4366,1846,1704,993,852,711,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r13]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,(-624),(-742),(-892),(-1516),(-1398),27181],#[0,(-150),(-774),(-892),(-1042),(-1666),(-1784)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,57,(-774),(-892),(-1516),(-1666),(-1784)],#[0,0,0,0,0,0,0],#[0,(-624),(-742),(-892),(-1516),(-1398),27181]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-3806)],#[(-3806),(-3182),(-3064),(-2914),(-2290),(-2172),(-1548)],#[(-3300),(-3182),(-3032),(-2408),(-2290),(-2140),(-1516),(-1398),(-774),(-624),0,2520,10080],#[37138,19498,6898,(-662),(-3182),(-3300),(-3182),(-3032),(-2408),(-2290),(-2140),(-1516),(-1398),(-774),(-624),0,2520,10080,22680],#[229517,186677,148877,116117,87538,59818,37138,19498,6898,(-662),(-3182),(-3300),(-3182),(-3032),(-2408),(-2290),(-2140),(-1516),(-1398),(-774),(-624),0,2520,10080,22680],#[594181,521101,453061,390061,332101,279181,231301,188461,150661,117901,89322,61602,38922,21282,8682,1122,(-1398),(-1516),(-892),(-742),(-624),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[594181,521101,453061,390061,332101,279181,231301,188461,150661,117901,89322,61602,38922,21282,8682,1122,(-1398),(-1516),(-892),(-742),(-624),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r13]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1909,5463,5581,27938,6121,7801],#[0,1680,541,5581,7261,8941,7801],#[0,0,0,0,0,0,0],#[0,1680,541,5581,7261,8941,7801],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[15602],#[15602,16742,15062,10022,8342,9481,7801],#[68281,49801,34681,22921,14521,9481,7801,8941,7261,2221,541,1680,0],#[249721,211081,175801,143881,115321,90121,68281,49801,34681,22921,14521,9481,7801,8941,7261,2221,541,1680,0],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],G7R.r19,G7R.r15]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,1680,3396,3835,4808,4854,4680],#[0,545,1020,2700,3174,4854,3546],#[0,0,0,0,0,0,0],#[0,545,1020,2700,3174,4854,3546],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[8399],#[8400,6720,6246,4566,4091,3546,3719],#[45546,30426,18666,10266,5226,3546,4854,3174,2700,1020,545,0,1680],#[206826,171546,139626,111066,85866,64026,45546,30426,18666,10266,5226,3546,4854,3174,2700,1020,545,0,1680],#[485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320],G7R.r19,G7R.r15]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g9Bonuses : Array (Array ℤ) := #[G7R.r18,G7R.r0,G7R.r18,G7R.r0,G7R.r0]
def g9Credit (i v : Cell) : ℤ := ((g9Bonuses[(i.val+1)/9-1]?.getD #[])[v.val]?).getD 0
def g9Rent : Array (Array ℤ) := #[G7R.r16,G7R.r0,G7R.r16,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,42231⟩
def g10Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10Credit (i v : Cell) : ℤ := ((g10Bonuses[(i.val+1)/10-1]?.getD #[])[v.val]?).getD 0
def g10Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g11Bonuses : Array (Array ℤ) := #[#[0,0,0,26946,43879,0,0,0,13463,0,0,0,13463,0,0,23,10520,36945,11294,23,46504,28165,0,36395,69320,36755,504,28165,0,1100,10744,35811,11518,1099,0,0,14563,1123,0,0,14563,0,0,0,45529,28596,45655,0,0],G7R.r0,#[0,0,0,0,1123,0,0,0,1099,19580,31579,19580,1100,0,0,19304,70121,100169,70896,19305,2525,504,31139,99454,140745,99310,31139,0,0,18755,68696,98485,69470,18755,0,0,0,18480,30480,18480,0,0,0,0,3811,0,0,0,0],G7R.r0]
def g11Credit (i v : Cell) : ℤ := ((g11Bonuses[(i.val+1)/11-1]?.getD #[])[v.val]?).getD 0
def g11Rent : Array (Array ℤ) := #[#[0,0,0,30781,44354,0,0,0,18523,860,(-365),86,17749,0,0,883,7180,23980,7180,109,46329,32550,185,23980,40780,23980,329,32190,0,1736,7180,23980,7180,961,0,0,19399,1759,769,985,18625,0,0,0,50365,33565,50840,0,0],G7R.r0,#[0,0,0,216,349,0,0,0,1123,23780,35995,23006,349,0,0,23528,70145,100385,70145,22754,1774,1160,35995,100110,130350,100110,36139,800,0,23831,69595,99835,69595,23057,0,0,899,23579,36030,22805,125,0,0,0,4710,1350,5185,0,0],G7R.r0]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,5185⟩
def g12Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12Credit (i v : Cell) : ℤ := ((g12Bonuses[(i.val+1)/12-1]?.getD #[])[v.val]?).getD 0
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,2115,5975,5256,5975,3250,44446],#[0,(-460),7100,5256,7952,416,2785],#[0,1819,6514,3860,19486,1595,1135]]
def a13v0Reserve : Array (Array ℤ) := #[#[6391],#[6391,4276,675,1135,416,3400,3860],#[46495,21295,6175,1135,1595,6635,3860,6514,1819,0,5040,20160,45360],G7R.r21]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,325,3240,2916,3240,469,40730],#[0,90,7626,3487,6852,(-684),(-360)],#[0,325,4997,2916,4730,(-450),(-360)]]
def a13v1Reserve : Array (Array ℤ) := #[#[2556],#[2556,2232,(-270),(-360),(-684),3006,2916],#[45000,19800,4680,(-360),(-450),4590,2916,4997,325,0,5040,20160,45360],G7R.r21]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Bonuses : Array (Array ℤ) := #[#[0,0,0,2237,0,0,0,0,29686,60527,75380,60020,30428,0,0,84985,139786,172663,140053,85727,52265,77721,125305,197604,230482,197872,126965,79145,0,135385,189333,222211,189601,136127,0,0,130227,161092,176180,160585,130969,0,0,0,154956,154234,155699,0,0],G7R.r0,G7R.r0]
def g14Credit (i v : Cell) : ℤ := ((g14Bonuses[(i.val+1)/14-1]?.getD #[])[v.val]?).getD 0
def g14Rent : Array (Array ℤ) := #[#[0,0,0,4757,0,0,0,0,9526,47927,65300,47420,10268,0,0,47185,109546,144943,109813,47927,1865,4641,64825,144684,180082,144952,66485,6065,0,47185,108693,144091,108961,47927,0,0,9267,47692,65300,47185,10009,0,0,0,3756,5554,4499,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,12600⟩
def g15Bonuses : Array (Array ℤ) := #[#[0,0,0,161499,157799,0,0,0,139362,178344,193919,177095,137639,0,0,150772,213713,247313,213239,149048,104073,81363,139718,220158,253758,219684,138913,79580,0,97094,159184,192784,158709,95371,0,0,30483,69488,85299,68240,28760,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g15Credit (i v : Cell) : ℤ := ((g15Bonuses[(i.val+1)/15-1]?.getD #[])[v.val]?).getD 0
def g15Rent : Array (Array ℤ) := #[#[0,0,0,164859,157799,0,0,0,172962,222024,240959,220775,171239,0,0,221332,294353,331313,293879,219608,157833,165363,240518,331038,367998,330564,239713,163580,0,221414,293584,330544,293109,219691,0,0,171603,220688,239859,219440,169880,0,0,0,161280,164640,161280,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,168000⟩
def g16Bonuses : Array (Array ℤ) := #[G7R.r17,G7R.r17,G7R.r0]
def g16Credit (i v : Cell) : ℤ := ((g16Bonuses[(i.val+1)/16-1]?.getD #[])[v.val]?).getD 0
def g16Rent : Array (Array ℤ) := #[G7R.r14,G7R.r14,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,113518⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,0,49061,67788,0,0,0,25224,0,1920,0,25223,0,0,1,2937,22905,3711,0,69740,49455,1809,22244,55370,22320,2029,49455,0,0,2061,21770,2835,1,0,0,25223,0,1920,0,25224,0,0,0,72126,46020,59935,0,0],#[0,0,0,6186,17388,0,0,0,4201,0,1920,0,4200,0,0,1,22595,52835,22595,0,19340,7514,2029,52704,83075,52560,2029,7010,0,0,22595,52010,22595,1,0,0,4200,0,1920,0,4200,0,0,0,21726,5700,9535,0,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,0,50081,67014,0,0,0,34464,6720,2135,5946,33689,0,0,6744,2960,16400,2960,5969,68989,51850,2685,16400,29840,16400,2829,51490,0,7596,2960,16400,2960,6822,0,0,35339,7619,3270,6845,34565,0,0,0,73025,52865,73500,0,0],#[0,0,0,9761,16614,0,0,0,4224,6720,12215,5946,3449,0,0,6744,33200,56720,33200,5969,18589,11530,12765,56720,80240,56720,12909,11170,0,7596,33200,56720,33200,6822,0,0,5099,7619,13350,6845,4325,0,0,0,22625,12545,23100,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,13565⟩
def g18Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,0,35621,58435,0,0,0,15144,0,3635,0,15144,0,0,1,8817,31520,9591,1,59394,36015,2810,30644,68421,31419,3314,36016,0,0,7941,30621,8715,1,0,0,15143,0,1986,0,15144,0,0,0,59275,35622,50695,0,0],#[0,0,0,1986,9828,0,0,0,1,0,5280,0,0,0,0,1,32675,62385,32675,0,11780,3314,5389,61944,98195,61800,5389,2810,0,1,32675,61250,32675,1,0,0,0,0,5280,0,0,0,0,0,14166,0,1315,0,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,0,43181,58435,0,0,0,29244,6540,3635,5766,28470,0,0,6564,7820,22940,7820,5790,60409,44950,4185,22940,38060,22940,4329,44591,0,7416,7820,22940,7820,6642,0,0,30119,7439,4770,6665,29345,0,0,0,64446,45966,64920,0,0],#[0,0,0,3881,9054,0,0,0,24,7560,14735,6786,(-751),0,0,7584,39080,64280,39080,6809,11029,5650,15285,64280,89480,64280,15429,5290,0,8436,39080,64280,39080,7662,0,0,899,8459,15870,7685,125,0,0,0,15065,6665,15540,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,14225⟩
def g20Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,0⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,0,17141,34074,0,0,0,3383,0,3635,0,3383,0,0,23,20600,56720,21374,23,39234,17535,2810,55844,102021,56619,3314,17535,0,0,19724,55821,20499,0,0,0,3383,23,1985,0,3384,0,0,0,34074,17141,32215,0,0],#[0,0,0,1985,3108,0,0,0,0,8400,20399,8400,0,0,0,8400,59216,89264,59991,8400,5060,3314,20509,88824,136835,88680,20509,2810,0,8400,58341,88130,59115,8400,0,0,0,8400,20400,8400,0,0,0,0,7446,3635,0,0,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,0,22656,34549,0,0,0,12078,(-545),(-90),(-1319),11304,0,0,(-522),10815,29295,10815,(-1296),36524,24425,460,29295,47775,29295,604,24065,0,331,10815,29295,10815,(-444),0,0,12954,354,1044,(-420),12180,0,0,0,40560,25440,41035,0,0],#[0,0,0,521,2334,0,0,0,24,17640,28175,16866,(-751),0,0,17664,59240,87800,59240,16889,4309,2290,28725,87800,116360,87800,28869,1930,0,18516,59240,87800,59240,17742,0,0,899,18539,29310,17765,125,0,0,0,8345,3305,8820,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,8820⟩
def g24Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,none,none,none,none,none,none,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,some g9,some g10,some g11,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,6,1,1,1,1,6,6,6,6,1,1,1,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,1,1,6,6,6,6,6,1,1,1,6,6,6,1,1],#[1,1,1,9,9,1,1,1,9,9,9,9,1,1,1,9,9,9,9,9,9,9,9,9,9,9,9,1,1,9,9,9,9,9,1,1,1,9,9,9,1,1,1,1,9,1,9,1,1],#[1,1,1,11,11,1,1,1,11,1,1,1,11,1,1,11,11,11,11,11,11,11,1,11,11,11,11,11,1,11,11,11,11,11,1,1,11,11,1,1,11,1,1,1,11,11,11,1,1],#[1,1,1,14,1,1,1,1,14,14,14,14,14,1,1,14,14,14,14,14,14,14,14,14,14,14,14,14,1,14,14,14,14,14,1,1,14,14,14,14,14,1,1,1,14,14,14,1,1],#[1,1,1,15,15,1,1,1,15,15,15,15,15,1,1,15,15,15,15,15,15,15,15,15,15,15,15,15,1,15,15,15,15,15,1,1,15,15,15,15,15,1,1,1,1,1,1,1,1],#[1,1,1,16,16,1,1,1,16,16,16,16,16,1,1,16,16,16,16,16,1,16,16,16,16,16,16,16,1,16,16,16,16,16,1,1,16,16,16,16,16,1,1,1,1,16,1,1,1],#[1,1,1,17,17,1,1,1,17,1,17,1,17,1,1,17,17,17,17,1,17,17,17,17,17,17,17,17,1,1,17,17,17,17,1,1,17,1,17,1,17,1,1,1,17,17,17,1,1],#[1,1,1,19,19,1,1,1,19,1,19,1,19,1,1,19,19,19,19,19,19,19,19,19,19,19,19,19,1,1,19,19,19,19,1,1,19,1,19,1,19,1,1,1,19,19,19,1,1],#[1,1,1,23,23,1,1,1,23,1,23,1,23,1,1,23,23,23,23,23,23,23,23,23,23,23,23,23,1,1,23,23,23,1,1,1,23,23,23,1,23,1,1,1,23,23,23,1,1],#[1,1,1,1,11,1,1,1,11,11,11,11,11,1,1,11,11,11,11,11,11,11,11,11,11,11,11,1,1,11,11,11,11,11,1,1,1,11,11,11,1,1,1,1,11,1,1,1,1],#[1,1,1,19,19,1,1,1,19,1,19,1,1,1,1,19,19,19,19,1,19,19,19,19,19,19,19,19,1,19,19,19,19,19,1,1,1,1,19,1,1,1,1,1,19,1,19,1,1],#[1,1,1,23,23,1,1,1,1,23,23,23,1,1,1,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,23,23,23,23,1,1,1,23,23,23,1,1,1,1,23,23,1,1,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,1,0,0,2,0,3,0,0,4,5,6,7,0,8,0,0,0,9,0,0,0,2,0,0,0,0,6,10,7,0,0,0,11,0,0,0,0,0,0,0,12,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g6Credit,fun _ _ => 0,fun _ _ => 0,g9Credit,g10Credit,g11Credit,g12Credit,fun _ _ => 0,g14Credit,g15Credit,g16Credit,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[383860,404020,411015,438060,416094,520581,428184,516135,497516,525000,424640,879610,423316,564044,756609,664638,413700,890805,421921,900900,801795,558600,431635,1520385,416094,472947,497516,857220,383860,1075070,383860,664638,514210,464100,539319,1533855,383860,473340,501791,1031940,383860,1550625,383860,659400,933110,500220,383860,1700175,428184] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-6218),(-57439),(-6486),0,0,0,(-107076),(-236880),(-275485),(-237654),(-107851),0,0,(-236856),(-342700),(-363280),(-342700),(-237630),(-4511),(-55670),(-274935),(-363280),(-383860),(-363280),(-274791),(-56029),0,(-236004),(-342700),(-363280),(-342700),(-236778),0,0,(-106201),(-235980),(-274350),(-236754),(-106975),0,0,0,(-475),(-54654),0,0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace DelacorteSevenWinningForwardFirstCaseSecond
abbrev CurrentH2 : Prop := OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
theorem receiver (every : ∀q:Equiv.Perm Cell,q 47=0 → q 23=48 → q 35=6 → q 41=42 → q 11=35 → q 17=43 → q 44=7 → q 19=47 → q 29=13 → q 39=1 → q 20=5 → q 43=14 → q 21=34 → q 27=41 → q 9=28 → trueScore q≤57192) : CurrentH2 := by
 intro g inj a48 a24 a36 a42 a12 a18 a45 a20 a30 a40 a21 a44 a22 a28 a10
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
 have p44:q 43=14:=by rw [coords,a44];rfl
 have p22:q 21=34:=by rw [coords,a22];rfl
 have p28:q 27=41:=by rw [coords,a28];rfl
 have p10:q 9=28:=by rw [coords,a10];rfl
 have solved:=every q p48 p24 p36 p42 p12 p18 p45 p20 p30 p40 p21 p44 p22 p28 p10
 change SevenMixedOriginalObjective.registered g≤4*(57192:ℤ)
 have eq:SevenMixedOriginalObjective.registered g=4*trueScore q:=SevenOneOriginalBoard.scale g
 omega
def freeSeats : List Cell := [2,3,4,8,9,10,11,12,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,36,37,38,39,40,44,45,46]
def expected (i:Cell) : List Cell := if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [35] else if i=17 then [43] else if i=44 then [7] else if i=19 then [47] else if i=29 then [13] else if i=39 then [1] else if i=20 then [5] else if i=43 then [14] else if i=21 then [34] else if i=27 then [41] else if i=9 then [28] else freeSeats
theorem firstExactly : ∀i,GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2First.allowed i=expected i:=by decide +kernel
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=35) (p17:q 17=43) (p44:q 44=7) (p19:q 19=47) (p29:q 29=13) (p39:q 39=1) (p20:q 20=5) (p43:q 43=14) (p21:q 21=34) (p27:q 27=41) (p9:q 9=28) : ∀i,q i∈GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2First.allowed i:=by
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
 by_cases e43:i=43
 · subst i;change q 43∈([14]:List Cell);exact List.mem_singleton.mpr p43
 simp only [if_neg e43]
 by_cases e21:i=21
 · subst i;change q 21∈([34]:List Cell);exact List.mem_singleton.mpr p21
 simp only [if_neg e21]
 by_cases e27:i=27
 · subst i;change q 27∈([41]:List Cell);exact List.mem_singleton.mpr p27
 simp only [if_neg e27]
 by_cases e9:i=9
 · subst i;change q 9∈([28]:List Cell);exact List.mem_singleton.mpr p9
 simp only [if_neg e9]
 have vacant:q i∉([0,48,6,42,35,43,7,47,13,1,5,14,34,41,28]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h47|h23|h35|h41|h11|h17|h44|h19|h29|h39|h20|h43|h21|h27|h9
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
  · exact e43 (q.injective (h43.trans p43.symm))
  · exact e21 (q.injective (h21.trans p21.symm))
  · exact e27 (q.injective (h27.trans p27.symm))
  · exact e9 (q.injective (h9.trans p9.symm))
 have allFree : ∀s:Cell,s∉([0,48,6,42,35,43,7,47,13,1,5,14,34,41,28]:List Cell) → s∈freeSeats:=by decide +kernel
 exact allFree (q i) vacant
end DelacorteSevenWinningForwardFirstCaseSecond

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,11,15,16,18,19,22,26,30,32,33,37,38,39],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[3,4,12],[2,3,4,8,12,20,21,27,29,33,36,40,44,45,46],[12,27,36,40,45],[28],[9,10,11,15,19,22,26,29,33,37,38,39],[35],[2,3,4],[44,45,46],[20,27,44,45,46],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[43],[47],[5],[34],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,15,19,20,21,27,29,33,36,37,39,40,44,45],[41],[13],[2,3,4,8,12,20,21,27,36,40,44,45,46],[6],[3,8,9,11,12,15,19,21,27,29,33,36,37,39,40,45,46],[1],[42],[14],[7],[2,3,4,8,12,21,27,36,40,45,46],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,3,6,7,8,9,10,4,11,12,13,14,15,9,16,17,18,19,20,4,21,7,22,0,23,0,13,24,19,6,25,0,26,6,27,0,28,0,29,30,31,0,32,3]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[2,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1],[0,1,2,3,4,5,6],[1,3,5,6],[4],[5],[0],[6],[2,3,6],[1],[0,1,2,3,5,6],[2],[0,1,3,5,6],[3,4,5],[2,3,4,6]]
def viewRow : Array ℕ := #[0,1,2,3,3,4,3,5,6,7,2,8,3,9,10,11,2,10,2,10,9,7,2,10,3,5,6,8,0,12,0,11,13,2,5,9,0,5,5,9,0,10,0,14,12,15,0,9,3,0,1,2,3,3,16,3,5,6,9,2,9,3,0,0,17,2,12,2,8,8,10,2,10,3,5,6,10,0,10,0,17,5,2,5,10,0,5,5,12,0,9,0,9,9,5,0,9,3]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 382*((u:ℤ)-3),fun k u => 0+(-382)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,(-840),0,0,(-153),20771],#[0,(-2520),(-3360),(-4200),(-5040),(-7560),(-8400)],#[0,0,0,0,0,0,0],#[0,0,0,(-840),0,0,(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-840),0,0,(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[(-9240)],#[(-11760),(-9240),(-8400),(-7560),(-6720),(-4200),(-3360)],#[(-10080),(-9240),(-6720),(-5880),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440],#[10920,3360,(-2520),(-6720),(-9240),(-10080),(-9240),(-6720),(-5880),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000],#[96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[439320,401520,365400,330960,298200,267120,237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[653520,607320,562800,519960,478800,439320,401520,365400,330960,298200,267120,237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000],G7R.r12,G7R.r8,G7R.r6,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-840),(-840),(-2520),(-2673),17258],#[0,(-840),6338,(-2520),(-3360),(-4200),(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,(-840),(-1680),0,(-3360)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-840),(-1680),0,(-3360)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-5880)],#[(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680)],#[(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440],#[(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000],#[26880,17640,10080,4200,0,(-2520),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[98280,80640,64680,50400,37800,26880,17640,10080,4200,0,(-2520),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000],#[239400,211680,185640,161280,138600,117600,98280,80640,64680,50400,37800,26880,17640,10080,4200,0,(-2520),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000],#[441000,403200,367080,332640,299880,268800,239400,211680,185640,161280,138600,117600,98280,80640,64680,50400,37800,26880,17640,10080,4200,0,(-2520),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000],G7R.r11,G7R.r7,G7R.r5,G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,1680,764,2444,1527,45971],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,1680,764,2520,1527,45971],#[0,0,0,0,0,0,0],#[0,1680,764,2444,1527,3207,2291],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[3971],#[3054,3971,2291,3207,1527,2444,764],#[10538,5498,3818,4734,3054,3971,2291,3207,1527,2444,764,1680,0],#[111338,86138,64298,45818,30698,18938,10538,5498,3818,4734,3054,3971,2291,3207,1527,2444,764,1680,0],#[332182,287738,245738,207098,171818,139898,111338,86138,64298,45818,30698,18938,10538,5498,3818,4734,3054,3971,2291,3207,1527,2444,764,1680,0],#[608771,546611,487811,432371,380291,331571,286211,244211,205571,170291,138371,109811,84611,62771,44291,29171,17411,9011,3971,2291,3207,1527,2444,764,1680,0,1680,6720,15120,26880,42000],#[674291,608771,546611,487811,432371,380291,331571,286211,244211,205571,170291,138371,109811,84611,62771,44291,29171,17411,9011,3971,2291,3207,1527,2444,764,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r4,G7R.r10,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,2749,687,2367,1375,43222],#[0,0,0,0,0,0,0],#[0,0,0,1680,5269,0,0],#[0,0,0,0,0,0,0],#[0,0,2673,687,2367,1375,43222],#[0,0,0,0,0,0,0],#[0,3589,6262,6949,5956,7636,6644],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[9698],#[11379,9699,8019,9011,7331,8323,4735],#[11379,9699,8019,9011,7331,8323,4735,3055,1375,2367,687,1680,0],#[34899,23139,14739,9699,8019,9011,7331,8323,6643,3055,1375,2367,687,1680,0,1680,6720,15120,26880],#[144099,115539,90339,68499,50019,34899,23139,14739,9699,8019,9011,7331,8323,6643,3055,1375,2367,687,1680,0,1680,6720,15120,26880,42000],#[335924,290564,248564,209924,174644,142724,114164,88964,67124,48644,33524,21764,13364,8324,6644,7636,5956,6949,5269,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[678644,613124,550964,492164,436724,384644,335924,290564,248564,209924,174644,142724,114164,88964,67124,48644,33524,21764,13364,8324,6644,7636,5956,6949,5269,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r4,G7R.r9,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,0,2520,0,0,0,0,0,0,0,2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,3360⟩
def g7Rent : Array (Array ℤ) := #[G7R.r20,#[0,0,0,2520,(-687),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,#[0,0,0,1833,(-382),0,0,0,7407,0,0,0,1680,0,0,0,0,0,0,0,0,10538,0,0,0,0,0,1527,0,38640,0,0,0,31920,0,0,7255,0,0,0,535,0,0,0,5575,4047,11149,0,0],G7R.r0,G7R.r20]
def g7 : JointOffer := ⟨fun i s => ((g7Rent[(i.val+1)/7-1]?.getD #[])[s.val]?).getD 0,2061⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,8858,9011,0,0,0,11073,0,0,0,12753,0,0,0,0,0,0,0,15884,14738,0,0,0,0,0,17411,0,37113,0,0,0,37800,0,0,17487,0,0,0,18175,0,0,0,16265,21764,31233,0,0],G7R.r23,G7R.r0,G7R.r23,G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,32454⟩
def g9Rent : Array (Array ℤ) := #[G7R.r22,G7R.r0,G7R.r22,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,9622⟩
def g10Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g11Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3360),(-1680),0,0,0,0,0,0,0,(-2673),0,0,(-2520),0,0,0,(-1909),0,0,840,0,0,0,(-1833),0,0,0,(-153),(-1833),(-1833),0,0,0,0,0,0,0,0,0],G7R.r0,#[0,0,0,0,(-687),0,0,0,993,0,0,0,(-687),0,0,0,0,0,0,0,382,3055,0,0,0,0,0,687,0,0,0,0,0,0,0,0,840,0,0,0,(-1833),0,0,0,5575,2215,10844,0,0],G7R.r0]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,2367⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2520),840,0,0,0,2520,1985,0,1985,(-153),0,0,(-1680),0,0,0,(-1069),40778,0,3360,1985,0,1985,687,0,0,0,2367,(-993),687,0,0,0,0,0,43451,0,0,0],#[0,0,0,76,4429,0,0,0,(-3589),3971,0,2291,(-5269),0,0,3971,0,0,0,1298,6262,4276,0,0,0,0,0,1909,0,4811,0,0,0,2138,0,0,(-2215),3818,0,2138,(-4887),0,0,0,12982,4582,0,0,0],#[0,0,0,(-1375),(-382),0,0,0,(-2062),0,0,0,(-3742),0,0,0,0,0,0,0,687,1680,0,0,0,0,0,(-687),0,15273,0,0,0,12600,0,0,(-2215),0,0,0,(-4887),0,0,0,5880,840,11149,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,(-2903)⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,12600⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g16Rent : Array (Array ℤ) := #[G7R.r24,G7R.r24,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,7713⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-6720),(-1680),0,0,0,0,(-5575),0,(-5575),(-2673),0,0,(-5880),0,0,0,(-5269),0,0,840,(-5575),0,(-5575),(-1833),0,0,0,(-153),(-5193),(-1833),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,6720,10080,5040,2520,0,0,6720,0,0,0,4047,0,0,10920,0,0,0,11531,0,0,7560,0,0,0,4887,0,0,5575,6567,11607,4887,2902,0,0,0,0,0,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,4887⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-5040),(-1680),0,0,0,0,0,0,0,(-2673),0,0,(-4200),0,0,0,(-3589),0,0,840,0,0,0,(-1833),0,0,0,(-153),(-3513),(-1833),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-1680),5880,0,4200,(-3360),0,0,5880,0,0,0,3207,0,6185,0,0,0,0,0,3818,0,6720,0,0,0,4047,0,0,(-305),5727,0,4047,(-2978),0,0,0,0,6491,20160,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,4047⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,0⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-8705),(-10385),(-10385),2215,0,0,(-8705),0,0,0,(-11378),0,0,(-9545),0,0,0,(-8935),0,0,(-7865),0,0,0,(-10538),0,0,5269,(-8858),(-8858),(-10538),2596,0,0,0,0,0,0,0,0],#[0,0,0,305,1298,0,0,0,0,0,0,0,(-1680),0,0,0,0,0,0,0,0,4505,0,0,0,0,0,2138,0,0,0,0,0,0,0,0,1375,0,0,0,(-1298),0,0,0,0,4811,15120,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,(-1298)⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,some g7,some g8,some g9,some g10,some g11,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[391975,412135,419237,446040,427408,523396,434968,527673,487277,525000,430080,879824,424200,571735,598615,617629,413280,891126,421680,900900,801474,558600,429775,1520706,427408,476051,487277,857220,391975,1074856,391975,617629,520190,470400,552797,1533534,391975,477960,503695,1031940,391975,1550946,391975,659400,932896,506520,391975,1699854,434968] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-13135),(-63955),(-13822),0,0,0,(-113400),(-243180),(-283920),(-244860),(-115080),0,0,(-243180),(-350815),(-371395),(-350815),(-245853),(-11989),(-59755),(-283080),(-371395),(-391975),(-371395),(-282469),(-62122),0,(-242340),(-350815),(-371395),(-350815),(-245013),0,0,(-112025),(-243333),(-282393),(-245013),(-114698),0,0,0,(-5269),(-59449),0,0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
def nextRoom : ℤ := 4529
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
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
  · exact straightPriceReceipt 420 3 proj false (-275) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded0 : matched 0=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay0 : gate 0=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded1 : matched 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay1 : gate 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded2 : matched 2=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay2 : gate 2=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded3 : matched 3=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay3 : gate 3=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded4 : matched 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay4 : gate 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded5 : matched 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay5 : gate 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded6 : matched 6=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay6 : gate 6=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded7 : matched 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay7 : gate 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded8 : matched 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay8 : gate 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded9 : matched 9=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay9 : gate 9=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded10 : matched 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay10 : gate 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded11 : matched 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay11 : gate 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded12 : matched 12=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay12 : gate 12=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded13 : matched 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay13 : gate 13=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded14 : matched 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay14 : gate 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded15 : matched 15=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay15 : gate 15=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded16 : matched 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay16 : gate 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded17 : matched 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay17 : gate 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded18 : matched 18=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay18 : gate 18=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded19 : matched 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay19 : gate 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded20 : matched 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay20 : gate 20=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded21 : matched 21=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay21 : gate 21=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded22 : matched 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay22 : gate 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded23 : matched 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay23 : gate 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded24 : matched 24=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay24 : gate 24=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded25 : matched 25=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay25 : gate 25=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded26 : matched 26=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay26 : gate 26=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded27 : matched 27=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay27 : gate 27=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded28 : matched 28=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay28 : gate 28=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded29 : matched 29=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay29 : gate 29=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded30 : matched 30=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay30 : gate 30=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded31 : matched 31=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay31 : gate 31=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded32 : matched 32=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay32 : gate 32=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded33 : matched 33=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay33 : gate 33=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded34 : matched 34=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay34 : gate 34=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded35 : matched 35=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay35 : gate 35=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded36 : matched 36=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay36 : gate 36=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded37 : matched 37=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay37 : gate 37=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded38 : matched 38=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay38 : gate 38=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded39 : matched 39=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay39 : gate 39=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded40 : matched 40=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay40 : gate 40=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded41 : matched 41=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay41 : gate 41=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded42 : matched 42=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay42 : gate 42=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded43 : matched 43=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay43 : gate 43=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded44 : matched 44=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay44 : gate 44=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded45 : matched 45=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay45 : gate 45=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded46 : matched 46=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay46 : gate 46=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded47 : matched 47=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay47 : gate 47=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded48 : matched 48=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay48 : gate 48=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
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
    have e : matched j=true := by
      fin_cases j
      · exact funded0
      · exact funded1
      · exact funded2
      · exact funded3
      · exact funded4
      · exact funded5
      · exact funded6
      · exact funded7
      · exact funded8
      · exact funded9
      · exact funded10
      · exact funded11
      · exact funded12
      · exact funded13
      · exact funded14
      · exact funded15
      · exact funded16
      · exact funded17
      · exact funded18
      · exact funded19
      · exact funded20
      · exact funded21
      · exact funded22
      · exact funded23
      · exact funded24
      · exact funded25
      · exact funded26
      · exact funded27
      · exact funded28
      · exact funded29
      · exact funded30
      · exact funded31
      · exact funded32
      · exact funded33
      · exact funded34
      · exact funded35
      · exact funded36
      · exact funded37
      · exact funded38
      · exact funded39
      · exact funded40
      · exact funded41
      · exact funded42
      · exact funded43
      · exact funded44
      · exact funded45
      · exact funded46
      · exact funded47
      · exact funded48
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · intro j s hs miss
    have e : gate j=true := by
      fin_cases j
      · exact repay0
      · exact repay1
      · exact repay2
      · exact repay3
      · exact repay4
      · exact repay5
      · exact repay6
      · exact repay7
      · exact repay8
      · exact repay9
      · exact repay10
      · exact repay11
      · exact repay12
      · exact repay13
      · exact repay14
      · exact repay15
      · exact repay16
      · exact repay17
      · exact repay18
      · exact repay19
      · exact repay20
      · exact repay21
      · exact repay22
      · exact repay23
      · exact repay24
      · exact repay25
      · exact repay26
      · exact repay27
      · exact repay28
      · exact repay29
      · exact repay30
      · exact repay31
      · exact repay32
      · exact repay33
      · exact repay34
      · exact repay35
      · exact repay36
      · exact repay37
      · exact repay38
      · exact repay39
      · exact repay40
      · exact repay41
      · exact repay42
      · exact repay43
      · exact repay44
      · exact repay45
      · exact repay46
      · exact repay47
      · exact repay48
    have hh := List.all_eq_true.mp e s hs
    simp only [decide_eq_false miss,Bool.false_or] at hh
    exact of_decide_eq_true hh
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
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
  · exact straightPriceReceipt 420 3 proj false (-382) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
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
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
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
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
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
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace DelacorteSevenWinningForwardFirstCaseSecond
theorem finish : CurrentH2 := by
 apply receiver
 intro q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h21 h27 h9
 by_contra ng
 have high:57192 < trueScore q:=lt_of_not_ge ng
 have e0:=enter q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h21 h27 h9
 have e1:∀i,q i∈GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.allowed i:=GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2First.coversEveryPhysicalBoard q e0 high
 exact (not_le_of_gt high) (GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.capOnEveryMatchingGrid q e1)
end DelacorteSevenWinningForwardFirstCaseSecond

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := DelacorteSevenWinningForwardFirstCaseSecond.finish
