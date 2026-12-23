import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open scoped BigOperators
open Finset
/- Complete the second child in the reverse second seven-grid branch. For the thirteen fixed numbered tiles in its printed statement, any board above the target must fit three successively smaller seat menus. Each transition and the final bound are certified by integral assignment prices and the actual divisor moments, with no numerical optimizer used by Lean. The centered divisor identity and ancestral case splits are due to thehalvo, sbkoth and meishijin10086. -/

namespace G7R
def r0 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r1 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]
def r2 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000]
def r3 : Array ℤ := #[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]
def r4 : Array ℤ := #[756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000]
def r5 : Array ℤ := #[807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440]
def r6 : Array ℤ := #[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]
def r7 : Array ℤ := #[1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080]
def r8 : Array ℤ := #[706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000]
def r9 : Array ℤ := #[807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360]
def r10 : Array ℤ := #[444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000]
def r11 : Array ℤ := #[807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760]
def r12 : Array ℤ := #[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880]
def r13 : Array ℤ := #[1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120]
def r14 : Array ℤ := #[0,0,0,40331,43891,0,0,0,36543,48003,56063,46171,36151,0,46766,49517,82943,108743,82463,45631,48931,0,58134,108143,133943,107663,56063,42669,48331,49951,81263,107063,81263,47880,49846,0,38611,48871,57171,47880,38220,0,0,0,52289,45951,59571,0,0]
def r15 : Array ℤ := #[0,0,0,32771,33811,0,0,0,31503,30363,30863,18451,6082,0,46766,31877,52703,70943,42143,7831,8782,0,32934,70343,88583,59783,10703,0,34757,22231,40943,59183,30863,0,9526,0,5260,7960,11811,0,0,0,0,0,8858,0,16140,0,0]
def r16 : Array ℤ := #[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]
def r17 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-43206),(-38640),(-33600),0,0]
def r18 : Array ℤ := #[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]
def r19 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5020,0,0,0,0,0,5382,(-2901),0,0,0,0,4640,0,0,0]
def r20 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5697,0,0,0,0,0,5697,(-3420),0,0,0,0,4797,0,0,0]
def r21 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-38640),(-33600),0,0]
def r22 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53653,50293,0,0]
def r23 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3834,0,0,0,0]
def r24 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r25 : Array ℤ := #[0,(-2520),(-5040),(-7560),(-10080),(-12600),(-15120)]
def r26 : Array ℤ := #[0,(-226),(-1066),(-1291),(-2131),(-2971),(-3811)]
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
namespace RegisteredFinalReverseSecondIntegerCredit2First
def permittedChairs : Array (List Cell) := #[[2,3,4,8,9,10,11,12,14,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46],[21],[43],[35],[47],[5],[48],[13],[6],[1],[42],[41],[7],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,3,0,4,5,0,0,6,0,0,0,0,0,7,0,0,0,0,0,8,0,0,0,9,0,10,0,11,12,0,0,13,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[3],[6],[5],[0],[1]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,3,0,2,4,0,0,2,0,0,0,0,0,5,0,0,0,0,0,4,0,0,0,4,0,2,0,3,5,0,0,4,0,0,0,0,0,0,0,0,4,0,0,0,5,0,0,0,0,0,4,0,3,3,0,0,2,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,5,0,4,0,2,4,0,0,4,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 240*((u:ℤ)-3),fun k u => 0+(-240)*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 420*((u:ℤ)-3),fun k u => 0+(-420)*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 840*((u:ℤ)-3),fun k u => 0+(-840)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 240*((u:ℤ)-3),fun k u => 0+(-240)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,(-840),(-1066),2271,569,2429,21449],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r26,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r26,G7R.r26,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[(-5943)],#[(-5943),(-5103),(-4877),(-4037),(-3811),(-2971),(-2132)],#[(-7848),(-7622),(-6782),(-5943),(-5103),(-4877),(-4037),(-3811),(-2971),(-2132),(-1292),(-1066),(-226)],#[(-10593),(-11433),(-10593),(-9753),(-8913),(-8688),(-7848),(-7622),(-6782),(-5943),(-5103),(-4877),(-4037),(-3811),(-2971),(-2132),(-1292),(-1066),(-226)],#[33538,22618,13378,5818,(-62),(-4262),(-6782),(-7622),(-6782),(-5942),(-5102),(-4877),(-4037),(-3811),(-2971),(-2132),(-1292),(-1066),(-226),0,840,3360,7560,13440,21000],#[134338,113338,94018,76378,60418,46138,33538,22618,13378,5818,(-62),(-4262),(-6782),(-7622),(-6782),(-5942),(-5102),(-4877),(-4037),(-3811),(-2971),(-2132),(-1292),(-1066),(-226),0,840,3360,7560,13440,21000],#[295618,264538,235138,207418,181378,157018,134338,113338,94018,76378,60418,46138,33538,22618,13378,5818,(-62),(-4262),(-6782),(-7622),(-6782),(-5942),(-5102),(-4877),(-4037),(-3811),(-2971),(-2132),(-1292),(-1066),(-226),0,840,3360,7560,13440,21000],#[521189,480029,440549,402749,366629,332189,299429,268349,238949,211229,185189,160829,138149,117149,97829,80189,64229,49949,37349,26429,17189,9629,3749,(-451),(-2971),(-3811),(-2971),(-2131),(-1291),(-1066),(-226),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640],G7R.r11,G7R.r9,G7R.r5,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,(-2520),(-5040),(-3040),(-7231),(-7126),10514],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r25,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r25,G7R.r25,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-29400)],#[(-29400),(-26880),(-24360),(-21840),(-19320),(-16800),(-14280)],#[(-29400),(-26880),(-24360),(-21840),(-19320),(-16800),(-14280),(-11760),(-9240),(-6720),(-4200),(-1680),840],#[(-31920),(-29400),(-26880),(-24360),(-21840),(-19320),(-16800),(-14280),(-11760),(-9240),(-6720),(-4200),(-1680),840,3360,7560,13440,21000,30240],#[(-30240),(-29400),(-26880),(-24360),(-21840),(-19320),(-16800),(-14280),(-11760),(-9240),(-6720),(-4200),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[(-9240),(-16800),(-22680),(-26880),(-29400),(-30240),(-29400),(-26880),(-24360),(-21840),(-19320),(-16800),(-14280),(-11760),(-9240),(-6720),(-4200),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[71400,53760,37800,23520,10920,0,(-9240),(-16800),(-22680),(-26880),(-29400),(-30240),(-29400),(-26880),(-24360),(-21840),(-19320),(-16800),(-14280),(-11760),(-9240),(-6720),(-4200),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[227640,199920,173880,149520,126840,105840,86520,68880,52920,38640,26040,15120,5880,(-1680),(-7560),(-11760),(-14280),(-15120),(-14280),(-11760),(-9240),(-6720),(-4200),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],G7R.r10,G7R.r8,G7R.r4,G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,351,771,1123,3611,4820,49040],#[0,1680,2031,2451,2803,3583,5600],#[0,2017,3697,4477,4829,5249,5600],#[0,0,0,0,0,0,0],#[0,351,771,1123,3611,4820,49040],#[0,0,0,0,0,0,0],#[0,4049,3697,4477,4829,5249,5600],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[15125],#[15126,14774,14354,14002,11986,10306,9526],#[22740,17700,16020,14003,12323,11971,11551,11200,10420,8403,6723,6371,5951],#[117940,92740,70900,52420,37300,25540,17140,12100,10420,8403,6723,6371,5951,5600,4820,2803,1123,771,351],#[338560,294340,252340,213700,178420,146500,117940,92740,70900,52420,37300,25540,17140,12100,10420,8403,6723,6371,5951,5600,4820,2803,1123,771,351],#[612080,549920,491120,435680,383600,334880,289520,247520,208880,173600,141680,113120,87920,66080,47600,32480,20720,12320,7280,5600,5249,4829,4477,3697,1680,0,1680,6720,15120,26880,42000],#[677600,612080,549920,491120,435680,383600,334880,289520,247520,208880,173600,141680,113120,87920,66080,47600,32480,20720,12320,7280,5600,5249,4829,4477,3697,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r7,G7R.r13,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,5980,5860,3480,4749,4869,46314],#[0,1680,4583,6263,6383,7651,7771],#[0,1269,1389,4291,5971,7651,7771],#[0,0,0,0,0,0,0],#[0,5980,5860,3480,4749,4869,46314],#[0,0,0,0,0,0,0],#[0,4157,4583,6263,6383,7651,7771],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[17389],#[17389,15709,14029,13909,12640,12520,9618],#[18611,15709,14029,13909,12640,12520,10840,7938,6258,6138,4869,4749,3069],#[39520,27760,19360,14320,12640,12520,11251,11131,9451,6549,4869,4749,3480,4583,1680,0,1680,6720,15120],#[148720,120160,94960,73120,54640,39520,27760,19360,14320,12640,12520,11251,11131,9451,6549,4869,4749,3480,4583,1680,0,1680,6720,15120,26880],#[337051,291691,249691,211051,175771,143851,115291,90091,68251,49771,34651,22891,14491,9451,7771,7651,6383,6263,4583,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[679771,614251,552091,493291,437851,385771,337051,291691,249691,211051,175771,143851,115291,90091,68251,49771,34651,22891,14491,9451,7771,7651,6383,6263,4583,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r7,G7R.r12,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Bonuses : Array (Array ℤ) := #[#[0,0,0,3580,0,0,0,0,15511,33271,40911,23880,0,0,27594,43366,83091,108471,75051,24360,7080,0,60143,116451,141831,108411,42951,8977,38760,53400,91011,116391,83451,36209,17594,0,36780,53340,61220,44789,21269,0,0,0,44757,38000,44480,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6Credit (i v : Cell) : ℤ := ((g6Bonuses[(i.val+1)/6-1]?.getD #[])[v.val]?).getD 0
def g6Rent : Array (Array ℤ) := #[#[0,0,0,7780,6720,0,0,0,8791,32431,44271,29760,6720,0,10794,34126,79731,109311,78411,28560,10440,0,46703,108891,138471,107571,42951,8137,11880,34080,77571,107151,76731,30329,10874,0,9900,32340,44420,30509,7829,0,0,0,14517,11960,20960,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,7560⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,1057,2114,3171,4229,5286,37146],#[0,1057,2114,3171,4229,6749,7806],#[0,0,0,0,0,0,0],#[0,2520,3577,4634,5691,6749,7806],#[0,2520,3577,4746,5691,6749,7806],#[0,0,0,0,0,0,0],#[0,1057,2114,3171,4229,5286,37340]]
def a7v0Reserve : Array (Array ℤ) := #[#[17319],#[17321,16263,15206,14148,13091,12033,9515],#[18783,17726,16668,15611,13092,12035,10977,9920,8862,7805,5286,4229,3171],#[18783,17726,16668,15611,13092,12035,10977,9920,8862,7805,5286,4229,3171,2114,1057,0,2520,10080,22680],#[53412,35772,23172,15612,13092,12035,10977,9920,8862,7805,5286,4229,3171,2114,1057,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[241460,198620,160820,128060,96006,68286,45606,27966,15366,7806,5286,4229,3171,2114,1057,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[604340,531260,463220,400220,342260,289340,241460,198620,160820,128060,96006,68286,45606,27966,15366,7806,5286,4229,3171,2114,1057,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r6]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,(-1057),(-2114),(-2214),(-3466),(-3983),26677],#[0,(-834),(-1351),(-2409),(-2703),(-3760),(-4817)],#[0,0,0,0,0,0,0],#[0,(-1057),(-2114),(-2409),(-3466),(-3983),(-4817)],#[0,(-834),(-1351),(-2409),(-2703),(-3760),(-4817)],#[0,0,0,0,0,0,0],#[0,(-1057),(-2114),(-2409),(-3466),(-3983),26677]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-13864)],#[(-13862),(-12806),(-11750),(-11454),(-10398),(-9879),(-9046)],#[(-13100),(-12266),(-11749),(-10914),(-10397),(-9341),(-9045),(-7989),(-6932),(-6637),(-5580),(-5062),(-4228)],#[26703,9063,(-3537),(-11097),(-13617),(-13100),(-12266),(-11749),(-10914),(-10397),(-9341),(-9045),(-7989),(-6932),(-6637),(-5580),(-5062),(-4228),(-3171)],#[225980,183140,145340,112580,81920,54200,31520,13880,1280,(-6280),(-8800),(-8283),(-7226),(-6931),(-5875),(-4818),(-4523),(-3466),(-2948),(-2114),(-1057),0,2520,10080,22680],#[593677,520597,452557,389557,331597,278677,230797,187957,150157,117397,86737,59017,36337,18697,6097,(-1463),(-3983),(-3466),(-2409),(-2114),(-1057),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[593677,520597,452557,389557,331597,278677,230797,187957,150157,117397,86737,59017,36337,18697,6097,(-1463),(-3983),(-3466),(-2409),(-2114),(-1057),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r6]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Bonuses : Array (Array ℤ) := #[G7R.r0,#[0,0,0,0,0,0,0,0,105986,135271,0,0,0,0,83389,0,184726,0,156531,0,0,0,126483,199831,230491,0,0,3803,46900,90340,0,175651,0,0,0,0,0,0,79320,56409,0,0,0,0,1477,0,0,0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,135271,134751,91080,28800,0,0,127960,184726,0,0,67440,0,0,0,0,230491,0,87937,0,46900,90340,0,175651,136231,0,0,0,32560,0,79320,0,4749,0,0,0,1477,0,0,0,0],G7R.r0,G7R.r0]
def g8Credit (i v : Cell) : ℤ := ((g8Bonuses[(i.val+1)/8-1]?.getD #[])[v.val]?).getD 0
def g8Rent : Array (Array ℤ) := #[G7R.r0,#[0,0,0,15120,26880,0,0,0,109346,150391,23520,35280,43680,0,83389,15120,211606,35280,196851,48720,53760,0,150003,235111,274171,48720,50400,59243,60340,118900,40320,224371,53760,55440,56940,0,30240,42000,129720,111849,60300,0,0,0,44977,51900,56940,0,0],G7R.r0,#[0,0,0,15120,26880,0,0,0,3360,150391,158271,126360,72480,0,0,143080,211606,35280,40320,116160,53760,0,23520,35280,274171,48720,138337,55440,60340,118900,40320,224371,189991,55440,56940,0,62800,42000,129720,55440,65049,0,0,0,44977,51900,56940,0,0],G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,114060⟩
def g9Bonuses : Array (Array ℤ) := #[G7R.r15,G7R.r0,G7R.r15,G7R.r0,G7R.r0]
def g9Credit (i v : Cell) : ℤ := ((g9Bonuses[(i.val+1)/9-1]?.getD #[])[v.val]?).getD 0
def g9Rent : Array (Array ℤ) := #[G7R.r14,G7R.r0,G7R.r14,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,88620⟩
def g10Bonuses : Array (Array ℤ) := #[#[0,0,0,46920,56060,0,0,0,24314,55371,75851,71540,57551,0,11446,43417,96440,134660,113960,73160,65240,0,49694,119300,157520,136820,81251,56637,0,30840,81749,119969,99749,62397,53143,0,0,29857,50577,46866,33237,0,0,0,4137,10220,29420,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10Credit (i v : Cell) : ℤ := ((g10Bonuses[(i.val+1)/10-1]?.getD #[])[v.val]?).getD 0
def g10Rent : Array (Array ℤ) := #[#[0,0,0,38520,35900,0,0,0,44474,70491,82571,66500,37391,0,45046,75337,123320,153140,120680,64760,38360,0,90014,154580,184400,151940,81251,38157,47040,76200,122069,151889,119909,67437,39703,0,47040,71857,84177,68706,39957,0,0,0,44457,42140,49580,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,48720⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,(-1529),(-1860),171,2069,3540,39360],#[0,(-331),(-1860),37,2069,3540,3209],#[0,1471,3503,5400,5069,3540,5620],#[0,0,0,0,0,0,0]]
def a11v0Reserve : Array (Array ℤ) := #[#[1679],#[1680,3209,3540,1508,(-389),(-1860),(-331)],#[9820,5620,3540,5069,5400,3503,1471,0,4200,16800,37800,67200,105000],#[205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200],G7R.r16]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-891),(-2363),(-3063),(-2874),(-2003),31043],#[0,871,1080,1269,569,(-903),(-1794)],#[0,209,1080,1269,629,(-183),(-1794)],#[0,0,0,0,0,0,0]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-1794)],#[(-1794),(-903),569,1269,1080,209,0],#[(-1794),(-183),629,1269,1080,209,0,4200,16800,37800,67200,105000,151200],#[151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800],G7R.r16]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12Credit (i v : Cell) : ℤ := ((g12Bonuses[(i.val+1)/12-1]?.getD #[])[v.val]?).getD 0
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,2511,8223,9077,8703,6980,51200],#[0,(-374),7186,7177,10634,4094,9220],#[0,2026,7137,6191,8703,4094,5620]]
def a13v0Reserve : Array (Array ℤ) := #[#[12796],#[12797,10285,5246,3720,4094,5817,6191],#[50980,25780,10660,5620,4094,8703,6191,7066,2026,0,5040,20160,45360],G7R.r18]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,551,3294,3846,3774,(-560),40886],#[0,551,8111,3846,6760,(-560),266],#[0,(-71),4714,3223,4263,(-463),(-631)]]
def a13v1Reserve : Array (Array ℤ) := #[#[3214],#[3215,2663,(-80),(-631),(-560),3774,3223],#[44729,19529,4409,(-631),(-463),4263,3223,4714,(-71),0,5040,20160,45360],G7R.r18]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Bonuses : Array (Array ℤ) := #[#[0,0,0,12506,9460,0,0,0,23846,55803,71460,54963,15900,0,29597,66603,120526,153923,111277,45083,0,0,91563,162069,185706,142740,61777,0,50409,86283,128331,151649,109163,46417,0,0,53183,73860,79677,53700,14677,0,0,0,43220,34400,31334,0,0],#[0,0,0,15423,5580,0,0,0,30789,96046,123540,100246,36803,0,14477,104626,191849,237083,191520,97066,0,0,139891,243697,283051,233289,124066,10306,36354,125371,204600,239754,190471,99466,1066,0,68214,122191,139846,107071,39789,0,0,0,41991,45009,35146,0,0],G7R.r0]
def g14Credit (i v : Cell) : ℤ := ((g14Bonuses[(i.val+1)/14-1]?.getD #[])[v.val]?).getD 0
def g14Rent : Array (Array ℤ) := #[#[0,0,0,15026,9460,0,0,0,18806,58323,76500,57483,20620,0,9437,59043,120526,156443,121037,57363,15340,0,76443,154509,190426,155020,76577,17860,10089,58563,117931,153849,118923,58697,15340,0,17583,55900,74317,55900,19397,0,0,0,12660,16440,20934,0,0],#[0,0,0,17943,5580,0,0,0,25749,98566,128580,102766,37643,0,(-5683),97066,191849,239603,197400,105466,15340,0,124771,236137,283891,241689,134986,28166,(-3966),97651,190320,238074,196351,107866,16406,0,28734,100351,130606,105391,40629,0,0,0,7551,23169,20866,0,0],G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,20380⟩
def g15Bonuses : Array (Array ℤ) := #[#[0,0,0,161260,153900,0,0,0,140837,179897,194294,173483,134063,0,105289,152971,213997,246134,208934,142703,99683,0,143169,220777,252914,215714,134714,75000,51963,98514,157426,189563,152843,90060,45706,0,32154,70014,84651,64440,25380,0,0,0,0,0,2700,0,0],G7R.r0,G7R.r0]
def g15Credit (i v : Cell) : ℤ := ((g15Bonuses[(i.val+1)/15-1]?.getD #[])[v.val]?).getD 0
def g15Rent : Array (Array ℤ) := #[#[0,0,0,164620,153900,0,0,0,174437,223577,241334,217163,167663,0,159049,223531,294637,330134,289574,213263,153443,0,243969,331657,367154,326594,235514,159000,159483,222834,291826,327323,287243,214380,153226,0,173274,221214,239211,215640,166500,0,0,0,161280,164640,163980,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,168000⟩
def g16Bonuses : Array (Array ℤ) := #[#[0,0,0,71994,41774,0,0,0,0,0,134751,91080,28800,0,0,127960,0,209871,0,67440,0,0,0,0,0,185077,87937,0,0,0,144991,0,136231,65234,0,0,32560,66160,0,0,4748,0,0,0,0,0,0,0,0],#[0,0,0,71994,41774,0,0,0,105985,0,0,0,0,0,83388,0,0,209871,156531,0,0,0,126483,199831,0,185077,0,3803,0,0,144991,0,0,65234,0,0,0,66160,0,56408,0,0,0,0,0,0,0,0,0],G7R.r0]
def g16Credit (i v : Cell) : ℤ := ((g16Bonuses[(i.val+1)/16-1]?.getD #[])[v.val]?).getD 0
def g16Rent : Array (Array ℤ) := #[#[0,0,0,88794,68654,0,0,0,1206,16800,168351,134760,75840,0,7926,152686,34806,253551,53760,124560,53760,0,41526,51606,54966,242197,148417,57120,34806,51606,206677,65046,197917,122354,53760,0,87526,131206,68406,65046,66434,0,0,0,61686,65046,61686,0,0],#[0,0,0,88794,68654,0,0,0,107191,16800,33600,43680,47040,0,91314,24726,34806,253551,210291,57120,53760,0,168009,251437,54966,242197,60480,60923,34806,51606,206677,65046,61686,122354,53760,0,54966,131206,68406,121454,61686,0,0,0,61686,65046,61686,0,0],G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,122166⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,0,51061,66601,0,0,0,23820,0,2420,1,25501,0,68063,1334,3920,24860,6052,1201,74461,0,1463,20632,54232,25214,4934,61500,67861,1,472,20752,3263,3494,75420,0,24781,121,2781,0,26460,0,0,0,74098,49072,68812,0,0],#[0,0,0,6601,16561,0,0,0,4200,1800,3612,121,4201,0,20243,3494,24523,53863,23203,1,22441,0,4934,53923,83863,53203,3254,9000,19081,1201,23563,51103,23203,1334,22440,0,4201,1,2652,0,4440,0,0,0,23338,8932,18172,0,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,0,48849,65249,0,0,0,32820,6720,2420,5369,33389,0,68843,8834,4700,18140,4700,5909,72449,0,5691,18140,31580,18140,4580,54426,72089,10949,4700,18140,5180,9837,75043,0,38249,10949,6889,10437,38817,0,0,0,78206,59509,85969,0,0],#[0,0,0,10149,16049,0,0,0,4800,8520,13880,6329,3689,0,20843,10814,36500,59600,35660,6209,21929,0,17511,59780,82880,58940,14720,13746,23609,12449,36020,59120,35660,9657,24043,0,9269,11789,17389,10437,8157,0,0,0,28406,19369,35329,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,17157⟩
def g18Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,0,37621,59041,0,0,0,13740,0,4940,1,15421,0,57872,1334,9800,33260,11932,541,62101,0,3983,29032,66832,33637,7477,50552,60061,1,6352,29152,7943,0,61929,0,14701,1,2401,0,16380,0,0,0,60298,39061,59572,0,0],#[0,0,0,2401,9001,0,0,0,0,1800,6972,121,1,0,12683,3494,34603,65292,33283,1,14881,0,8294,63163,98983,63434,6614,4800,11521,1201,33643,60343,33283,1334,14880,0,1,1,6012,0,240,0,0,0,15778,2212,8932,0,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,0,42969,57689,0,0,0,28620,7560,4940,6209,29189,0,61283,9674,10580,25700,10580,6749,64889,0,8211,25700,40820,25700,7100,48546,64529,11789,10580,25700,11060,10677,67483,0,34049,11789,9409,11277,34617,0,0,0,70646,53629,78409,0,0],#[0,0,0,4269,8489,0,0,0,600,9360,16400,7169,(-511),0,13283,11654,42380,67160,41540,7049,14369,0,20031,67340,92120,66500,17240,7866,16049,13289,41900,66680,41540,10497,16483,0,5069,12629,19909,11277,3957,0,0,0,20846,13489,27769,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,18837⟩
def g20Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Bonuses : Array (Array ℤ) := #[#[0,0,0,35737,59977,0,0,0,5077,56469,94400,105189,106540,0,0,52100,125457,181129,175529,150069,154080,0,81260,171200,226871,221271,181043,168360,32437,83406,154649,210320,205200,183189,185866,0,72874,123066,161237,172626,174337,0,0,0,119014,142549,176849,0,0],G7R.r0]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[#[0,0,0,14737,9577,0,0,0,21877,60669,77600,58989,22540,0,16800,64700,125457,160129,125129,61869,19680,0,81260,158600,193271,158271,80243,21360,15637,62406,121049,155720,121200,61389,17866,0,22474,60066,77237,59226,23137,0,0,0,18214,20749,25649,0,0],G7R.r0]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,21000⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,0,19140,34497,0,0,0,1979,239,7151,0,3660,0,33728,2354,22579,58459,23691,540,36900,0,4800,54231,100431,58836,14985,30391,34860,0,18111,54351,19702,0,36728,0,2940,0,2400,0,4620,0,0,0,35097,20580,41091,0,0],#[0,0,0,2400,2280,0,0,0,0,10200,22091,8520,0,0,5963,11894,61940,92171,61842,8400,8160,0,23413,90042,137622,90314,21734,4800,4800,9600,56991,87222,57982,9734,8160,0,0,8400,21131,8399,239,0,0,0,9057,0,1680,0,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,0,28380,39740,0,0,0,17391,6411,7151,5060,17960,0,43334,8526,19511,37991,19511,5600,46940,0,10423,37991,56471,37991,9311,33957,46580,10640,19511,37991,19991,9529,49534,0,22820,10640,11620,10129,23389,0,0,0,52697,39040,60460,0,0],#[0,0,0,909,1769,0,0,0,600,19440,29840,17249,(-511),0,6563,21734,62540,90680,61700,17129,7649,0,33471,90860,119000,90020,30680,4506,9329,23369,62060,90200,61700,20577,9763,0,5069,22709,33349,21357,3957,0,0,0,14126,10129,21049,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,19369⟩
def g24Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,6,1,1,1,1,6,6,6,6,1,1,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,1,1,1,6,6,6,1,1],#[1,1,1,9,9,1,1,1,9,9,9,9,9,1,9,9,9,9,9,9,9,1,9,9,9,9,9,1,9,9,9,9,9,1,9,1,9,9,9,1,1,1,1,1,9,1,9,1,1],#[1,1,1,10,10,1,1,1,10,10,10,10,10,1,10,10,10,10,10,10,10,1,10,10,10,10,10,10,1,10,10,10,10,10,10,1,1,10,10,10,10,1,1,1,10,10,10,1,1],#[1,1,1,14,14,1,1,1,14,14,14,14,14,1,14,14,14,14,14,14,1,1,14,14,14,14,14,1,14,14,14,14,14,14,1,1,14,14,14,14,14,1,1,1,14,14,14,1,1],#[1,1,1,15,15,1,1,1,15,15,15,15,15,1,15,15,15,15,15,15,15,1,15,15,15,15,15,15,15,15,15,15,15,15,15,1,15,15,15,15,15,1,1,1,1,1,15,1,1],#[1,1,1,16,16,1,1,1,8,8,16,16,16,1,8,16,8,16,8,16,1,1,8,8,8,16,16,8,8,8,16,8,16,16,1,1,16,16,8,8,16,1,1,1,8,1,1,1,1],#[1,1,1,17,17,1,1,1,17,1,17,17,17,1,17,17,17,17,17,17,17,1,17,17,17,17,17,17,17,17,17,17,17,17,17,1,17,17,17,1,17,1,1,1,17,17,17,1,1],#[1,1,1,19,19,1,1,1,19,1,19,19,19,1,19,19,19,19,19,19,19,1,19,19,19,19,19,19,19,19,19,19,19,1,19,1,19,19,19,1,19,1,1,1,19,19,19,1,1],#[1,1,1,22,22,1,1,1,22,22,22,22,22,1,1,22,22,22,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,22,22,1,1,1,22,22,22,1,1],#[1,1,1,23,23,1,1,1,23,23,23,1,23,1,23,23,23,23,23,23,23,1,23,23,23,23,23,23,23,1,23,23,23,1,23,1,23,1,23,1,23,1,1,1,23,23,23,1,1],#[1,1,1,14,14,1,1,1,14,14,14,14,14,1,14,14,14,14,14,14,1,1,14,14,14,14,14,14,14,14,14,14,14,14,14,1,14,14,14,14,14,1,1,1,14,14,14,1,1],#[1,1,1,16,16,1,1,1,16,8,8,8,8,1,16,8,8,16,16,8,1,1,16,16,8,16,8,16,8,8,16,8,8,16,1,1,8,16,8,16,8,1,1,1,8,1,1,1,1],#[1,1,1,17,17,1,1,1,17,17,17,17,17,1,17,17,17,17,17,17,17,1,17,17,17,17,17,17,17,17,17,17,17,17,17,1,17,17,17,1,17,1,1,1,17,17,17,1,1],#[1,1,1,19,19,1,1,1,1,19,19,19,19,1,19,19,19,19,19,19,19,1,19,19,19,19,19,19,19,19,19,19,19,19,19,1,19,19,19,1,19,1,1,1,19,19,19,1,1],#[1,1,1,23,23,1,1,1,1,23,23,23,1,1,23,23,23,23,23,23,23,1,23,23,23,23,23,23,23,23,23,23,23,23,23,1,1,23,23,23,23,1,1,1,23,1,23,1,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,1,0,0,2,3,0,0,0,4,5,6,7,0,8,0,0,9,10,0,0,0,2,11,0,0,0,12,0,13,0,0,0,14,0,0,0,0,0,0,0,15,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g6Credit,fun _ _ => 0,g8Credit,g9Credit,g10Credit,fun _ _ => 0,g12Credit,fun _ _ => 0,g14Credit,g15Credit,g16Credit,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[394588,414928,422068,446269,434300,533060,439392,456120,528532,587703,433197,880980,436826,585778,770512,714875,426169,890160,435409,902460,800580,589167,451060,1524780,434300,486286,528532,671855,394588,1075440,394588,714875,527269,477469,557801,1533420,394588,486709,514103,1030380,394588,1551060,394588,858960,931260,513589,394588,1695780,439392] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-20749),(-71140),(-20720),0,0,0,(-121188),(-249349),(-287668),(-250700),(-120620),0,(-17126),(-247234),(-353428),(-374008),(-353428),(-250160),(-13520),0,(-284397),(-374008),(-394588),(-374008),(-285508),(-65563),(-13880),(-245119),(-353428),(-374008),(-352948),(-246231),(-10926),0,(-115760),(-245120),(-283200),(-245631),(-115191),0,0,0,(-7763),(-60480),0,0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace DelacorteSevenFinalReverseSecond
abbrev CurrentH2 : Prop := OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
theorem receiver (every : ∀q:Equiv.Perm Cell,q 47=0 → q 23=48 → q 35=6 → q 41=42 → q 11=43 → q 17=35 → q 44=7 → q 19=47 → q 29=13 → q 39=1 → q 20=5 → q 43=41 → q 7=21 → trueScore q≤57192) : CurrentH2 := by
 intro g inj a48 a24 a36 a42 a12 a18 a45 a20 a30 a40 a21 a44 a8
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
 have p45:q 44=7:=by rw [coords,a45];rfl
 have p20:q 19=47:=by rw [coords,a20];rfl
 have p30:q 29=13:=by rw [coords,a30];rfl
 have p40:q 39=1:=by rw [coords,a40];rfl
 have p21:q 20=5:=by rw [coords,a21];rfl
 have p44:q 43=41:=by rw [coords,a44];rfl
 have p8:q 7=21:=by rw [coords,a8];rfl
 have solved:=every q p48 p24 p36 p42 p12 p18 p45 p20 p30 p40 p21 p44 p8
 change SevenMixedOriginalObjective.registered g≤4*(57192:ℤ)
 have eq:SevenMixedOriginalObjective.registered g=4*trueScore q:=SevenOneOriginalBoard.scale g
 omega
def freeSeats : List Cell := [2,3,4,8,9,10,11,12,14,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46]
def expected (i:Cell) : List Cell := if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [43] else if i=17 then [35] else if i=44 then [7] else if i=19 then [47] else if i=29 then [13] else if i=39 then [1] else if i=20 then [5] else if i=43 then [41] else if i=7 then [21] else freeSeats
theorem firstExactly : ∀i,GridPrices.RegisteredFinalReverseSecondIntegerCredit2First.allowed i=expected i:=by decide +kernel
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=43) (p17:q 17=35) (p44:q 44=7) (p19:q 19=47) (p29:q 29=13) (p39:q 39=1) (p20:q 20=5) (p43:q 43=41) (p7:q 7=21) : ∀i,q i∈GridPrices.RegisteredFinalReverseSecondIntegerCredit2First.allowed i:=by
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
 · subst i;change q 43∈([41]:List Cell);exact List.mem_singleton.mpr p43
 simp only [if_neg e43]
 by_cases e7:i=7
 · subst i;change q 7∈([21]:List Cell);exact List.mem_singleton.mpr p7
 simp only [if_neg e7]
 have vacant:q i∉([0,48,6,42,43,35,7,47,13,1,5,41,21]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h47|h23|h35|h41|h11|h17|h44|h19|h29|h39|h20|h43|h7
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
  · exact e7 (q.injective (h7.trans p7.symm))
 have allFree : ∀s:Cell,s∉([0,48,6,42,43,35,7,47,13,1,5,41,21]:List Cell) → s∈freeSeats:=by decide +kernel
 exact allFree (q i) vacant
end DelacorteSevenFinalReverseSecond

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,11,16,18,19,22,26,30,32,38],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[9,10,11,15,16,19,22,26,27,29,30,32,33,37,38,39,45],[4,12],[21],[27,33,39,40,45],[28,36],[43],[9,10,11,15,16,18,19,22,26,27,30,32,37,38,39,45],[20,27,34],[44,45,46],[20,34,44,45,46],[9,10,11,15,19,22,29,30,32,37,38,39],[35],[9,11,15,19,29,33,37,38,39],[47],[5],[14],[8,9,11,15,19,29,33,36,37,38,39],[48],[2,3,4,8,9,11,12,19,27,29,33,36,37,39,40,44,45],[2,20,34],[13],[2,3,4,8,12,14,27,28,34,36,40,44,45],[9,11,19,26,29,33,37,38,39],[2,3,4,8,12,14,20,27,28,34,36,40,44,45],[6],[3,8,9,11,12,19,29,33,36,37,39,40,45],[1],[42],[41],[7],[2,3,4,8,12,36,40,45,46],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,3,6,7,8,3,9,10,11,12,13,14,15,16,17,18,19,20,21,4,22,7,23,0,24,0,13,25,26,27,28,0,29,27,30,0,31,0,32,33,34,0,35,3]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[2,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1],[3],[3,4,5,6],[4,5],[6],[2,4,6],[5],[1,2,4,5],[0],[2],[0,1,2,3,4,5,6],[0,2,4],[1],[0,1,2,4,5,6],[0,1,5,6],[2,3,4,6],[2,6]]
def viewRow : Array ℕ := #[0,1,2,3,3,4,3,5,6,7,3,8,3,0,8,9,2,10,11,8,12,13,11,8,3,14,6,15,0,16,0,9,14,2,14,12,0,17,14,12,0,8,0,10,16,18,0,12,3,0,1,2,3,3,7,3,12,6,4,3,16,3,8,0,19,2,12,2,10,10,12,2,8,3,3,6,20,0,8,0,19,14,2,14,8,0,2,14,16,0,12,0,8,12,2,0,12,3]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 169*((u:ℤ)-3),fun k u => 0+(-169)*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 420*((u:ℤ)-3),fun k u => 0+(-420)*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 596*((u:ℤ)-3),fun k u => 0+(-596)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => (-81)*((u:ℤ)-3),fun k u => 0+81*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,840,3329,2232,2483,21821],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,(-6720)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,(-6720),0,0],#[0,0,0,0,1731,0,(-6720)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[(-5880)],#[(-10080),(-5880),(-6720),(-5880),(-3360),840,0],#[(-12600),(-13440),(-12600),(-10080),(-5880),(-6720),(-5880),(-3360),840,0,840,3360,7560],#[(-12600),(-16800),(-19320),(-20160),(-19320),(-16800),(-12600),(-13440),(-12600),(-10080),(-5880),(-6720),(-5880),(-3360),840,0,840,3360,7560],#[54600,40320,27720,16800,7560,0,(-5880),(-10080),(-12600),(-13440),(-12600),(-10080),(-5880),(-6720),(-5880),(-3360),840,0,840,3360,7560,13440,21000,30240,41160],#[175560,151200,128520,107520,88200,70560,54600,40320,27720,16800,7560,0,(-5880),(-10080),(-12600),(-13440),(-12600),(-10080),(-5880),(-6720),(-5880),(-3360),840,0,840,3360,7560,13440,21000,30240,41160],#[357000,322560,289800,258720,229320,201600,175560,151200,128520,107520,88200,70560,54600,40320,27720,16800,7560,0,(-5880),(-10080),(-12600),(-13440),(-12600),(-10080),(-5880),(-6720),(-5880),(-3360),840,0,840,3360,7560,13440,21000,30240,41160],#[518280,477120,437640,399840,363720,329280,296520,265440,236040,208320,182280,157920,135240,114240,94920,77280,61320,47040,34440,23520,14280,6720,840,(-3360),(-5880),(-6720),(-5880),(-3360),840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],G7R.r11,G7R.r9,G7R.r5,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-840),605,(-3906),(-4746),11517],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-840),(-3360),0,(-6720)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,(-6720)],#[0,0,0,(-840),(-3360),0,(-6720)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-6720)],#[(-9240),(-6720),(-5880),(-3360),(-2520),0,840],#[(-9240),(-6720),(-5880),(-3360),(-2520),0,840,3360,7560,13440,21000,30240,41160],#[(-10080),(-9240),(-6720),(-5880),(-3360),(-2520),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[(-13440),(-12600),(-10080),(-9240),(-6720),(-5880),(-3360),(-2520),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040],#[7560,0,(-5880),(-10080),(-12600),(-13440),(-12600),(-10080),(-9240),(-6720),(-5880),(-3360),(-2520),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760],#[88200,70560,54600,40320,27720,16800,7560,0,(-5880),(-10080),(-12600),(-13440),(-12600),(-10080),(-9240),(-6720),(-5880),(-3360),(-2520),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760],#[236040,208320,182280,157920,135240,114240,94920,77280,61320,47040,34440,23520,14280,6720,840,(-3360),(-5880),(-6720),(-5880),(-3360),(-2520),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440],G7R.r10,G7R.r8,G7R.r4,G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,1562,1731,3757,3462,47868],#[0,0,0,0,0,1562,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,1562,1731,3292,3462,47868],#[0,0,0,0,0,0,0],#[0,4562,3123,3292,3462,5023,5193],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[6754],#[6924,6754,5193,5023,3462,3292,1731],#[15375,10335,8655,8485,6924,6754,5193,5023,3462,3292,1731,1562,0],#[116175,90975,69135,50655,35535,23775,15375,10335,8655,8485,6924,6754,5193,5023,3462,3292,1731,1562,0],#[336981,292575,250575,211935,176655,144735,116175,90975,69135,50655,35535,23775,15375,10335,8655,8485,6924,6754,5193,5023,3462,3292,1731,1562,0],#[611673,549513,490713,435273,383193,334473,289113,247113,208473,173193,141273,112713,87513,65673,47193,32073,20313,11913,6873,5193,5023,3462,3292,3123,1680,0,1680,6720,15120,26880,42000],#[677193,611673,549513,490713,435273,383193,334473,289113,247113,208473,173193,141273,112713,87513,65673,47193,32073,20313,11913,6873,5193,5023,3462,3292,3123,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r7,G7R.r13,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,1449,(-23),926,(-47),39285],#[0,949,0,0,0,0,0],#[0,0,0,2548,4228,0,0],#[0,0,0,0,0,0,0],#[0,0,1913,(-23),926,(-47),39285],#[0,0,0,0,0,0,0],#[0,2548,4228,5177,5170,5153,4181],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[5083],#[6763,5083,4134,5106,4158,5130,2582],#[8362,5814,4134,5106,4158,5130,4181,1633,(-47),926,(-23),1657,0],#[31014,19254,10854,5814,4134,5106,4158,5130,4181,1633,(-47),926,(-23),1657,0,1680,6720,15120,26880],#[140214,111654,86454,64614,46134,31014,19254,10854,5814,4134,5106,4158,5130,4181,1633,(-47),926,(-23),1657,0,1680,6720,15120,26880,42000],#[333461,288101,246101,207461,172181,140261,111701,86501,64661,46181,31061,19301,10901,5861,4181,5153,5170,5177,4228,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[676181,610661,548501,489701,434261,382181,333461,288101,246101,207461,172181,140261,111701,86501,64661,46181,31061,19301,10901,5861,4181,5153,5170,5177,4228,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r7,G7R.r12,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6Credit (i v : Cell) : ℤ := ((g6Bonuses[(i.val+1)/6-1]?.getD #[])[v.val]?).getD 0
def g6Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,840⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,1592,1731,3323,3462,35836],#[0,0,0,1592,1731,0,0],#[0,0,0,0,0,0,0],#[0,0,2659,0,4390,0,0],#[0,2520,2659,4251,4390,5982,6121],#[0,0,0,0,0,0,0],#[0,0,1592,1731,3323,3462,35268]]
def a7v0Reserve : Array (Array ℤ) := #[#[11175],#[11314,11175,9583,9444,7852,7713,5193],#[13973,13834,12242,12103,9583,9444,7852,7713,6121,5982,3462,3323,1731],#[13973,13834,12242,12103,9583,9444,7852,7713,6121,5982,3462,3323,1731,1592,0,2520,10080,22680,40320],#[49903,32263,19663,12103,9583,9444,7852,7713,6121,5982,3462,3323,1731,1592,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[239388,196548,158748,125988,94182,66462,43782,26142,13542,5982,3462,3323,1731,1592,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[602268,529188,461148,398148,340188,287268,239388,196548,158748,125988,94182,66462,43782,26142,13542,5982,3462,3323,1731,1592,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r6]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,(-139),(-1060),(-2063),(-3066),26217],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,(-3066)],#[0,(-921),(-1060),(-2063),(-3066),(-3987),(-4126)],#[0,0,0,0,0,0,0],#[0,0,(-139),(-492),(-2063),(-3066),26217]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-4126)],#[(-5129),(-4126),(-3987),(-3066),(-2063),(-1060),(-921)],#[(-10119),(-9198),(-8195),(-7192),(-7053),(-6132),(-5129),(-4126),(-3987),(-3066),(-2063),(-1060),(-921)],#[30062,12422,(-178),(-7738),(-10258),(-10119),(-9198),(-8195),(-7192),(-7053),(-6132),(-5129),(-4126),(-3987),(-3066),(-2063),(-1060),(-921),0],#[226211,183371,145571,112811,83528,55808,33128,15488,2888,(-4672),(-7192),(-7053),(-6132),(-5129),(-4126),(-3987),(-3066),(-2063),(-1060),(-921),0,2520,10080,22680,40320],#[593217,520137,452097,389097,331137,278217,230337,187497,149697,116937,87654,59934,37254,19614,7014,(-546),(-3066),(-2063),(-492),(-139),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[593217,520137,452097,389097,331137,278217,230337,187497,149697,116937,87654,59934,37254,19614,7014,(-546),(-3066),(-2063),(-492),(-139),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r6]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r23,G7R.r0,G7R.r23,G7R.r0,G7R.r0]
def g8Credit (i v : Cell) : ℤ := ((g8Bonuses[(i.val+1)/8-1]?.getD #[])[v.val]?).getD 0
def g8Rent : Array (Array ℤ) := #[G7R.r0,G7R.r17,G7R.r0,G7R.r17,G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,(-30240)⟩
def g9Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g9Credit (i v : Cell) : ℤ := ((g9Bonuses[(i.val+1)/9-1]?.getD #[])[v.val]?).getD 0
def g9Rent : Array (Array ℤ) := #[G7R.r20,G7R.r0,G7R.r20,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,4797⟩
def g10Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10Credit (i v : Cell) : ℤ := ((g10Bonuses[(i.val+1)/10-1]?.getD #[])[v.val]?).getD 0
def g10Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g11Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,19707,6694,0,0,0,5234,0,0,0,8058,0,0,3773,0,0,0,3854,38986,0,2005,0,0,0,0,0,0,0,1416,0,0,0,0,0,0,0,40206,0,0,0],G7R.r0,#[0,0,0,0,1416,0,0,0,0,0,0,0,2005,0,380,0,0,0,0,0,0,0,0,0,0,0,0,5234,8058,0,0,0,0,0,9853,0,6694,0,0,0,0,0,0,0,21468,16617,0,0,0],G7R.r0]
def g11Credit (i v : Cell) : ℤ := ((g11Bonuses[(i.val+1)/11-1]?.getD #[])[v.val]?).getD 0
def g11Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,7290,6559,0,0,0,10214,0,0,0,7149,0,0,9513,0,0,0,8998,39930,0,11945,0,0,0,9344,0,0,0,11945,10752,10021,0,0,0,0,0,46758,0,0,0],G7R.r0,#[0,0,0,(-731),(-508),0,0,0,677,0,0,0,81,0,840000,0,0,0,0,0,0,0,0,0,0,0,0,841,2530,0,0,0,0,0,3074,0,1756,0,0,0,1621,0,0,0,8130,5638,0,0,0],G7R.r0]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,10021⟩
def g12Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12Credit (i v : Cell) : ℤ := ((g12Bonuses[(i.val+1)/12-1]?.getD #[])[v.val]?).getD 0
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,1,1491,3668,0,0,0,465,4714,0,5608,1,0,0,0,0,0,0,1625,38980,0,0,1,0,0,0,0,0,0,1,2168,3883,0,0,0,0,0,42127,0,0,0],#[0,0,1,1850,5432,0,0,0,1,8048,0,4606,0,0,0,0,0,0,0,2899,0,0,0,0,0,0,0,1,0,8902,0,0,0,4756,0,0,1,8168,0,5066,0,0,0,0,14999,4490,0,0,0],#[0,0,1,0,2348,0,0,0,1706,0,0,0,6232,0,840001,0,0,0,0,0,4714,0,0,0,0,0,0,1,0,0,0,0,0,0,2808,0,1,0,0,0,1,0,0,0,5263,1,0,0,0]]
def g13Credit (i v : Cell) : ℤ := ((g13Bonuses[(i.val+1)/13-1]?.getD #[])[v.val]?).getD 0
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3550),(-2601),0,0,0,1054,1679,0,1679,(-2012),0,0,(-1328),0,0,0,(-1843),37489,0,0,1679,0,2017,0,0,0,0,2784,(-89),860,0,0,0,0,0,44317,0,0,0],#[0,0,0,196,4958,0,0,0,(-2006),6394,0,2952,(-4608),0,0,0,0,0,0,2952,0,0,0,0,0,0,0,1544,0,9090,0,0,0,4809,0,0,778,8501,0,5737,(-1362),0,0,0,17158,9124,0,0,0],#[0,0,0,(-2034),(-131),0,0,0,(-2306),0,0,0,(-2901),0,840000,0,0,0,0,0,2573,0,0,0,0,0,0,(-461),2907,0,0,0,0,0,3451,0,(-1227),0,0,0,(-1362),0,0,0,8508,4335,0,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,316⟩
def g14Bonuses : Array (Array ℤ) := #[G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38018,0,0,0,0,0,0,0,0,0,0,0,0,0,54818,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0]
def g14Credit (i v : Cell) : ℤ := ((g14Bonuses[(i.val+1)/14-1]?.getD #[])[v.val]?).getD 0
def g14Rent : Array (Array ℤ) := #[G7R.r24,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7778,0,0,0,0,0,0,0,0,0,0,0,0,0,14498,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g15Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3021,0,0],G7R.r0,G7R.r0]
def g15Credit (i v : Cell) : ℤ := ((g15Bonuses[(i.val+1)/15-1]?.getD #[])[v.val]?).getD 0
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,3021,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g16Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1731,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g16Credit (i v : Cell) : ℤ := ((g16Bonuses[(i.val+1)/16-1]?.getD #[])[v.val]?).getD 0
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1731,0,0,0,0,0,0,0,0,0,52852,56212,52852,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52852,56212,52852,0,0],G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,59572⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,1490,163,0,0,0,126,0,0,0,1342,0,0,928,0,0,0,0,0,0,0,575,0,2837,0,0,0,0,0,2167,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2608,0,0,1342,0,0,0,126,0,0,0,163,2641,0,0,0,0,0,0,0,0,0,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-5230),(-2601),0,0,0,1054,0,0,0,(-2012),0,0,(-3008),0,0,0,0,0,0,2784,(-3361),0,(-3023),0,0,0,0,2784,(-1769),860,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,(-1924),0,0,0,0,0,0,0,(-1924),0,0,0,0,0,0,6476,0,0,4214,0,0,0,(-68),0,0,0,3624,8731,860,0,0,0,0,0,0,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,860⟩
def g18Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,126,0,0,0,590,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,677,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,1517,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1342,0,0,0,126,0,0,1,164,0,0,462,0,0,0,0,15907,0,0,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-2601),0,0,0,1054,0,0,0,(-2012),0,0,0,0,0,0,0,0,0,2784,0,0,0,183,0,0,0,2784,(-89),860,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-272),8128,0,4687,(-2873),0,0,0,0,0,0,4687,0,0,0,0,0,0,0,0,0,10825,0,0,0,6543,0,0,2513,10236,0,7471,373,0,0,0,0,10859,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,7471⟩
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
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,4200⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,461,0,0,0,0,0,1515,0,0,0,589,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2777,0,1931,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1931,2845,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14226,18507,0,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-8779),0,(-11380),0,0,0,(-7725),0,0,0,(-10791),0,0,0,0,0,0,0,0,0,(-5994),0,0,0,(-8595),0,0,6023,(-5994),(-5507),(-7918),0,0,0,0,0,0,0,0,0],#[0,0,0,(-480),921,0,0,0,677,0,0,0,(-1924),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3462,0,0,0,1322,0,0,0,0,8448,19368,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,1322⟩
def g24Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,some g11,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,11,11,1,1,1,11,1,1,1,11,1,1,11,1,1,1,11,11,1,11,1,1,1,1,1,1,1,11,1,1,1,1,1,1,1,11,1,1,1],#[1,1,1,1,1,1,1,1,1,13,13,13,1,1,1,13,13,1,13,13,1,1,1,1,1,1,13,13,1,1,13,1,1,1,1,1,1,13,13,13,1,1,1,1,1,13,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,15,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1,1,1,1,1,1,1,8,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,17,17,1,1,1,17,1,1,1,17,1,1,17,1,1,1,1,1,1,1,17,1,17,1,1,1,1,1,17,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,19,1,1,1,19,1,1,1,19,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,19,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,23,1,1,1,1,1,23,1,1,1,23,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,23,1,23,1,1,1,1,1,1,1,1,1,1],#[1,1,13,13,13,1,1,1,13,13,1,13,1,1,1,1,1,1,1,13,1,1,1,1,1,1,1,13,1,13,1,1,1,13,1,1,13,13,1,13,1,1,1,1,13,13,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,14,1,1,1,1,1,1,1,1,1,1,1,1,1,14,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1],#[1,1,1,1,11,1,1,1,1,1,1,1,11,1,11,1,1,1,1,1,1,1,1,1,1,1,1,11,11,1,1,1,1,1,11,1,11,1,1,1,1,1,1,1,11,11,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,17,1,1,17,1,1,1,17,1,1,1,17,17,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,19,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,19,1,1,1,19,1,1,19,19,1,1,19,1,1,1,1,19,1,1,1],#[1,1,13,1,13,1,1,1,13,1,1,1,13,1,13,1,1,1,1,1,13,1,1,1,1,1,1,13,1,1,1,1,1,1,13,1,13,1,1,1,13,1,1,1,13,13,1,1,1],#[1,1,1,23,23,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,23,23,1,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,1,0,2,0,3,4,5,0,6,0,0,0,7,0,0,8,0,9,0,0,0,10,11,12,0,0,0,13,14,0,0,0,0,0,0,15,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g6Credit,fun _ _ => 0,g8Credit,g9Credit,g10Credit,g11Credit,g12Credit,g13Credit,g14Credit,g15Credit,g16Credit,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[1216739,1237150,1244296,1272635,1252186,1348267,1261797,456120,1309206,1360186,1266219,880677,1248658,1397980,1423717,1441660,1240258,890493,1248658,902247,800670,557171,1256680,1522872,1252186,1304694,1309206,1499431,1216739,1075107,1216739,1441660,1347847,1291417,1377529,1533402,1216739,1306428,1331424,1030593,1216739,1551078,1216739,858818,932711,1334257,1216739,1697688,1261797] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-840958),(-892984),(-842023),0,0,0,(-941638),(-1070158),(-1109408),(-1072759),(-942559),0,0,(-1069104),(-1175579),(-1196159),(-1175579),(-1072170),(-838289),0,(-1107186),(-1196159),(-1216739),(-1196159),(-1107701),(-889868),(-836277),(-1067374),(-1175579),(-1196159),(-1175241),(-1069975),(-836220),0,(-938177),(-1067374),(-1105947),(-1069298),(-938636),0,0,0,(-829647),(-883041),(-822561),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
def nextRoom : ℤ := 3436
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈RegisteredFinalReverseSecondIntegerCredit2Middle1.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount1 : certifiedAccount 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount2 : certifiedAccount 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false (-240) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true (-420) 0 (-1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount3 : certifiedAccount 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false (-840) 0 (-1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-240) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
theorem sparseTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have t : ∀j:Fin 25,∀b,directTag book j.val b=true:=by decide +kernel
  exact t ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
def paidAndAdmissible (i s:Cell) : Bool := (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈RegisteredFinalReverseSecondIntegerCredit2Middle1.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))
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
theorem bothAtPhysicalSeat (i s:Cell) (hs:s∈allowed i) : (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈RegisteredFinalReverseSecondIntegerCredit2Middle1.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))=true := by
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
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2First
theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈RegisteredFinalReverseSecondIntegerCredit2Middle1.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed RegisteredFinalReverseSecondIntegerCredit2Middle1.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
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
end RegisteredFinalReverseSecondIntegerCredit2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[18,32],[10,30],[9,10,11,15,19,22,27,29,37,38,39,45],[10,11,19,26,27,30,33,38,39,45],[4,12],[11,15,19,22,27,29,37,39,45],[21],[27,33,39,40,45],[28,36],[33,38,39],[43],[9,19,22,30,32,37],[20,27,34],[44,45],[20,45,46],[9,11,15,29,37,39],[35],[9,11,15,29,33,37,38],[47],[5],[14],[11,29,33,37,39],[48],[10,11,19,26,27,30,38,39,45],[8,12,27,36,40],[2],[13],[20,34,45,46],[3,8,40],[11,19,33,37,39],[2,4,12,20,27,28,34,36,40,44,45],[6],[8,11,12,19,33,36,37,39],[3,27,28,36,40,45],[1],[42],[41],[7],[8,12,36,40],[0],[10,11,15,19,22,27,29,37,38,39,45]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,8,26,0,27,0,28,29,30,31,32,0,33,34,35,0,36,0,37,38,39,0,40,41]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[2,4],[1,4],[1,2,3,4,5,6],[0,1],[3],[3,4,5,6],[4,5],[6],[1,2,3,4,5],[2,6],[1,2,4,5],[5],[0],[2],[1,4,5],[1,3,5],[1],[2,4,6],[0,1,5],[0,1,2,3,4,5,6],[0,3,4,5,6],[1,5],[4],[2,3],[2,3,4,5,6],[3,4,5],[3,4,6],[1,2,4],[1,5,6],[2,4,5],[0,1,3,5,6]]
def viewRow : Array ℕ := #[0,1,2,3,3,4,3,5,6,7,7,8,9,0,8,10,11,12,11,8,13,14,15,8,3,16,6,13,0,17,0,18,19,11,20,13,0,11,21,13,0,8,0,12,17,22,0,13,3,0,23,24,3,25,7,3,13,6,4,26,17,11,8,24,27,28,13,9,12,12,13,11,8,25,29,6,14,0,8,0,27,16,30,20,8,0,11,31,17,0,13,0,8,13,22,0,13,3]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 1211*((u:ℤ)-3),fun k u => (-791)+(-1211)*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 479*((u:ℤ)-3),fun k u => 0+(-479)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 840*((u:ℤ)-3),fun k u => 0+(-840)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,(-1104),(-1944),1993,4981,24653],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,(-8664)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,(-1944),0,(-8664)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[(-9768)],#[(-13968),(-9768),(-8664),(-7824),(-5304),(-1104),0],#[(-16488),(-17328),(-16488),(-13968),(-9768),(-8664),(-7824),(-5304),(-1104),0,840,3360,7560],#[23832,12912,3672,(-3888),(-9768),(-13968),(-16488),(-17328),(-16488),(-13968),(-9768),(-8664),(-7824),(-5304),(-1104),0,840,3360,7560],#[133296,112296,92976,75336,59376,45096,32496,21576,12336,4776,(-1104),(-5304),(-7824),(-8664),(-7824),(-5304),(-1104),0,840,3360,7560,13440,21000,30240,41160],#[294576,263496,234096,206376,180336,155976,133296,112296,92976,75336,59376,45096,32496,21576,12336,4776,(-1104),(-5304),(-7824),(-8664),(-7824),(-5304),(-1104),0,840,3360,7560,13440,21000,30240,41160],#[516336,475176,435696,397896,361776,327336,294576,263496,234096,206376,180336,155976,133296,112296,92976,75336,59376,45096,32496,21576,12336,4776,(-1104),(-5304),(-7824),(-8664),(-7824),(-5304),(-1104),0,840,3360,7560,13440,21000,30240,41160],#[516336,475176,435696,397896,361776,327336,294576,263496,234096,206376,180336,155976,133296,112296,92976,75336,59376,45096,32496,21576,12336,4776,(-1104),(-5304),(-7824),(-8664),(-7824),(-5304),(-1104),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],G7R.r11,G7R.r9,G7R.r5,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-4200),(-3536),(-7492),(-6388),15872],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,(-4200),0,(-10920)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,(-4200),0,(-10920)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-11760)],#[(-14280),(-11760),(-7560),(-5040),(-840),3360,7560],#[(-14280),(-11760),(-7560),(-5040),(-840),3360,7560,13440,21000,30240,41160,53760,68040],#[(-18480),(-14280),(-11760),(-7560),(-5040),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[2520,(-3360),(-7560),(-10080),(-10920),(-10080),(-7560),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760],#[57120,42840,30240,19320,10080,2520,(-3360),(-7560),(-10080),(-10920),(-10080),(-7560),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[178080,153720,131040,110040,90720,73080,57120,42840,30240,19320,10080,2520,(-3360),(-7560),(-10080),(-10920),(-10080),(-7560),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[231840,204120,178080,153720,131040,110040,90720,73080,57120,42840,30240,19320,10080,2520,(-3360),(-7560),(-10080),(-10920),(-10080),(-7560),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560],G7R.r10,G7R.r8,G7R.r4,G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g5Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,2295,0,0,0,0,0,0,0,3507,0,0,0,0,0,0,557,46298,0,0,3956,0,0,7277,0,0,0,0,7316,7277,0,0,0,0,0,49853,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-654),0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,2295,0,0,0,0,0,0,0,3507,0,0,0,0,0,0,557,46298,0,0,3956,0,0,0,0,0,0,0,7316,7277,0,0,0,0,0,49853,0,0,0],G7R.r0,#[0,0,0,0,1641,0,0,0,0,0,0,0,5001,0,0,0,0,0,0,0,4347,0,0,0,0,0,0,3878,(-2950),0,0,0,0,0,4942,0,(-3008),0,0,0,8302,0,0,0,(-2022),2647,0,0,0],G7R.r0,G7R.r0]
def g5 : JointOffer := ⟨fun i s => ((g5Rent[(i.val+1)/5-1]?.getD #[])[s.val]?).getD 0,8859⟩
def g6Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,840⟩
def g7Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2754,0,0,0,1211,0,0,3321,0,0,0,0,33922,0,5851,0,0,0,0,0,0,0,5851,0,4981,0,0,0,0,0,37478,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2520,0,0,0,0,0,0,(-1944),0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,#[0,0,0,0,826101,0,0,0,0,0,0,0,830311,0,0,0,0,0,0,0,830916,0,0,0,0,0,0,833905,837031,0,0,0,0,0,828377,0,839326,0,0,0,833417,0,0,0,840000,838691,0,0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,(-225),0,0,0,2530,0,0,0,987,0,0,3096,0,0,0,0,33698,0,5626,0,0,0,0,0,0,0,5626,7316,4757,0,0,0,0,0,37253,0,0,0]]
def g7 : JointOffer := ⟨fun i s => ((g7Rent[(i.val+1)/7-1]?.getD #[])[s.val]?).getD 0,842363⟩
def g8Rent : Array (Array ℤ) := #[G7R.r0,G7R.r21,G7R.r0,G7R.r21,G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,(-30240)⟩
def g9Rent : Array (Array ℤ) := #[G7R.r19,G7R.r0,G7R.r19,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,4639⟩
def g10Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g11Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1719,0,0,0,0,0,0,0,0,0,0],G7R.r0,#[0,0,0,0,0,0,0,0,1719,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6827,0,0,0,0,0,0,0,0],G7R.r0]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,1719⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,342,0,0,(-68),0,0,0,0,0,0,0,791,0,791,0,0,0,0,4981,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,(-869),0,0,0,0,0,0,0,0,0,0,0,0,0,0,7951,0,0,0,0,0,0,0,0,4981,0,0,0,5538,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5528,10588,0,0,0,0,0,0,0,3106,0,0,0,5147,0,0,0,0,10168,0,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,10509⟩
def g14Rent : Array (Array ℤ) := #[G7R.r24,G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g16Rent : Array (Array ℤ) := #[G7R.r22,G7R.r22,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,57013⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-869),0,0,0,1885,0,0,0,0,0,0,0,0,0,0,0,0,0,4981,0,0,0,0,0,0,0,4981,0,4112,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3770,0,0,0,8273,0,4981,0,0,0,0,0,0,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,4981⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-869),0,0,0,1885,0,0,0,0,0,0,0,0,0,0,0,0,0,4981,0,0,0,4112,0,0,0,4981,4151,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,6691,(-869),0,0,0,0,0,0,6691,0,0,0,0,0,0,0,0,0,0,0,0,0,10461,0,0,4981,14964,0,11672,0,0,0,0,0,0,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,11672⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,4200⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5851,0,0,0,4981,0,0,0,5851,0,4981,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,(-869),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4981,0,0,0,5538,0,0,0,0,0,0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,14221⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,some g5,some g6,some g7,some g8,some g9,some g10,some g11,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[396548,417919,423067,447369,430745,528662,441049,453747,485248,534876,431868,876395,427580,574560,602408,614040,419180,884785,427580,903322,802863,554967,445249,1527150,430745,486751,485248,658189,396548,1080815,396548,614040,528576,471660,1380990,1539396,396548,486751,513456,1029518,396548,1545084,396548,860853,930182,513631,396548,1693410,440825] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,0,(-72633),(-19848),0,0,0,(-122933),(-249080),(-287945),(-249949),(-118958),0,0,(-247195),(-355388),(-375968),(-355388),(-248738),(-12327),0,(-284848),(-375968),(-396548),(-375968),(-287388),(-63147),(-13509),(-244098),(-355388),(-375968),(-355388),(-244968),(-14271),0,(-117952),(-244098),(-280629),(-244968),(-112551),0,0,0,(-9611),(-59591),0,0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
def nextRoom : ℤ := 379
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈RegisteredFinalReverseSecondIntegerCredit2Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount1 : certifiedAccount 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount2 : certifiedAccount 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false (-169) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true (-420) 0 (-1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount3 : certifiedAccount 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false (-596) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 81 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
theorem sparseTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have t : ∀j:Fin 25,∀b,directTag book j.val b=true:=by decide +kernel
  exact t ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
def paidAndAdmissible (i s:Cell) : Bool := (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈RegisteredFinalReverseSecondIntegerCredit2Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))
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
theorem bothAtPhysicalSeat (i s:Cell) (hs:s∈allowed i) : (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈RegisteredFinalReverseSecondIntegerCredit2Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))=true := by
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
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Middle1
theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈RegisteredFinalReverseSecondIntegerCredit2Terminal.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed RegisteredFinalReverseSecondIntegerCredit2Terminal.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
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
end RegisteredFinalReverseSecondIntegerCredit2Middle1
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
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
  · exact straightPriceReceipt 420 2 proj true (-1211) (-791) (-1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor3 : paid 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false (-479) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-840) 0 (-1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices



open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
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
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredFinalReverseSecondIntegerCredit2Terminal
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
end RegisteredFinalReverseSecondIntegerCredit2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace DelacorteSevenFinalReverseSecond
theorem finish : CurrentH2 := by
 apply receiver
 intro q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h7
 by_contra ng
 have high:57192 < trueScore q:=lt_of_not_ge ng
 have e0:=enter q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h7
 have e1:∀i,q i∈GridPrices.RegisteredFinalReverseSecondIntegerCredit2Middle1.allowed i:=GridPrices.RegisteredFinalReverseSecondIntegerCredit2First.coversEveryPhysicalBoard q e0 high
 have e2:∀i,q i∈GridPrices.RegisteredFinalReverseSecondIntegerCredit2Terminal.allowed i:=GridPrices.RegisteredFinalReverseSecondIntegerCredit2Middle1.coversEveryPhysicalBoard q e1 high
 exact (not_le_of_gt high) (GridPrices.RegisteredFinalReverseSecondIntegerCredit2Terminal.capOnEveryMatchingGrid q e2)
end DelacorteSevenFinalReverseSecond

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := DelacorteSevenFinalReverseSecond.finish
