import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open scoped BigOperators
open Finset
/- Upper bound on the reverse-order seventh-grid H4 branch of the Delacorte
problem. One integral price sheet on the exact registered room leaves five
possible squares for tile 28. At square 1 one more genuine charge is needed;
at squares 2, 4, 20 and 34 the next sheet is terminal. All seven sheets pay
the divisor moments and the actual assignment of numbered tiles. There are
no further proof obligations or assumptions about other free seats. This is
not the full 7 by 7 root. The centered divisor identity and physical reductions
are due to thehalvo, sbkoth and meishijin10086. -/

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
def r9 : Array ℤ := #[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]
def r10 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]
def r11 : Array ℤ := #[1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240]
def r12 : Array ℤ := #[1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960]
def r13 : Array ℤ := #[0,0,75382,83744,73664,91524,0,0,93765,146924,168655,144111,92416,0,77841,148693,225867,264743,223565,146594,77280,82594,169351,263910,302786,261608,168003,82594,77519,148918,225580,264456,223278,146819,77280,0,94114,147785,168766,144972,92527,0,0,0,78320,83762,78320,0,0]
def r14 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-3360),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r15 : Array ℤ := #[0,0,14042,9569,14627,74851,0,0,6500,16068,24962,15557,6227,0,17602,16580,50162,76202,50162,15557,16891,10353,25235,76202,102242,76202,24962,10202,17568,17091,50162,76202,50162,16068,17178,0,7011,17091,25235,16580,6500,0,0,0,17017,9624,19320,0,0]
def r16 : Array ℤ := #[0,0,51862,43424,23264,37764,0,0,75925,106604,111535,76911,21856,0,53281,107333,174427,197543,146285,65954,0,41234,111191,195670,231186,180968,84003,1954,26079,80678,147260,182776,144958,66179,0,0,22514,66105,83726,63292,14207,0,0,0,0,2082,0,0,0]
def r17 : Array ℤ := #[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200]
def r18 : Array ℤ := #[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]
def r19 : Array ℤ := #[0,0,6993,0,7578,71144,0,0,13787,16068,18735,6810,0,0,9769,16307,42602,66122,42602,11850,20744,0,18224,62142,85662,62142,18462,16302,9735,7560,33582,57102,33582,7048,20758,0,0,3031,8655,2520,0,0,0,0,10517,604,12820,0,0]
def r20 : Array ℤ := #[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]
def r21 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,(-1680),0,0,0,0]
def r22 : Array ℤ := #[0,0,0,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r23 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,611,(-498),0,0,0,0,0,0,0,(-498),0,0,(-1804),0,0,0,(-385),840000,0,(-11),0,0,0,(-509),0,0,0,(-11),(-2235),(-509),0,0,0,0,0,840000,0,0,0]
def r24 : Array ℤ := #[0,0,0,2520,4368,0,0,0,0,0,0,5520,(-4032),0,0,0,0,0,0,0,0,4104,0,0,0,0,0,0,0,7752,0,0,0,4776,0,0,(-2448),7296,0,5232,(-4680),0,0,0,0,1296,0,0,0]
def r25 : Array ℤ := #[0,0,0,2520,5540,0,0,0,0,0,0,6841,(-2860),0,0,0,0,0,0,0,0,6077,0,0,0,0,0,0,0,10593,0,0,0,6425,0,0,697,9713,0,6866,(-2835),0,0,0,0,2423,0,0,0]
def r26 : Array ℤ := #[0,0,0,2520,8152,0,0,0,0,0,0,9067,(-248),0,0,0,0,0,0,0,0,2723,0,0,0,0,0,0,0,9983,0,0,0,8662,0,0,(-45),9892,0,8804,(-1418),0,0,0,0,1605,0,0,0]
def r27 : Array ℤ := #[0,0,0,0,6720,0,0,0,0,0,0,6259,(-1237),0,0,0,0,0,0,0,0,777,0,0,0,0,0,0,0,8319,0,0,0,9240,0,0,(-461),9999,0,9240,(-840),0,0,0,0,2077,0,0,0]
def r28 : Array ℤ := #[0,0,0,2520,0,0,0,0,0,0,0,6491,840,0,0,0,0,0,0,0,0,2024,0,0,0,0,0,0,0,10424,0,0,0,8018,0,0,344,10576,0,9355,(-725),0,0,0,0,2482,0,0,0]
def r29 : Array ℤ := #[0,0,0,0,8152,0,0,0,0,0,0,6795,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7508,0,0,0,26347,0,0,0,7417,0,16409,18787,0,0,0,0,9210,0,0,0]
def r30 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-3360),0,0,0,0,0,0,0,0,0,(-6648),(-3288),(-6648),0,0]
def r31 : Array ℤ := #[0,0,840000,0,840000,0,840000]
def r32 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,648,0,0,0,0,0,0,0,0,0,(-15960),(-10920),(-6072),0,0]
def r33 : Array ℤ := #[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]
def r34 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5946,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-9910),(-2239),5024,0,0]
def r35 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,(-2428),0,0,0,0,0,0,0,0,(-665),0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-3093),0,0,0,0,0,0,0,0,0,0,0,0]
def r36 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-215),3145,(-215),0,0]
def r37 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2637,5997,2637,0,0]
def r38 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r39 : Array ℤ := #[0,(-822),(-1644),(-2465),(-3287),(-4109),(-4931)]
def r40 : Array ℤ := #[0,(-256),(-511),(-767),(-1023),(-1279),(-1534)]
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
namespace RegisteredSevenReverseFourth
abbrev CurrentH4 : Prop := OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4
theorem receiver (every : ∀q:Equiv.Perm Cell,q 47=0 → q 23=48 → q 35=6 → q 41=42 → q 11=43 → q 17=35 → q 44=47 → q 19=41 → q 29=13 → q 39=7 → q 20∈([5,13,4,20,12]:List Cell) → trueScore q≤57192) : CurrentH4 := by
 intro g inj a48 a24 a36 a42 a12 a18 a45 a20 a30 a40 a21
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
 have p30:q 29=13:=by rw [coords,a30];rfl
 have p40:q 39=7:=by rw [coords,a40];rfl
 have p21:q 20∈([5,13,4,20,12]:List Cell):=by
   rcases a21 with p|p|p|p|p <;> rw [coords,p] <;> decide
 have solved:=every q p48 p24 p36 p42 p12 p18 p45 p20 p30 p40 p21
 change SevenMixedOriginalObjective.registered g≤4*(57192:ℤ)
 have eq:SevenMixedOriginalObjective.registered g=4*trueScore q:=SevenOneOriginalBoard.scale g
 omega
private def firstD0: List Cell := [1,2,3,4,5,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46]
private def firstD1: List Cell := [43]
private def firstD2: List Cell := [35]
private def firstD3: List Cell := [41]
private def firstD4: List Cell := [4,5,12,20]
private def firstD5: List Cell := [48]
private def firstD6: List Cell := [13]
private def firstD7: List Cell := [6]
private def firstD8: List Cell := [7]
private def firstD9: List Cell := [42]
private def firstD10: List Cell := [47]
private def firstD11: List Cell := [0]
def first (i:Cell): List Cell := ([firstD0,firstD0,firstD0,firstD0,firstD0,firstD0,firstD0,firstD0,firstD0,firstD0,firstD0,firstD1,firstD0,firstD0,firstD0,firstD0,firstD0,firstD2,firstD0,firstD3,firstD4,firstD0,firstD0,firstD5,firstD0,firstD0,firstD0,firstD0,firstD0,firstD6,firstD0,firstD0,firstD0,firstD0,firstD0,firstD7,firstD0,firstD0,firstD0,firstD8,firstD0,firstD9,firstD0,firstD0,firstD10,firstD0,firstD0,firstD11,firstD0]:List (List Cell)).getD i.val []
def fits (q:Equiv.Perm Cell) (M:Cell→List Cell):Prop:=∀i,q i∈M i
def freeSeats:List Cell:=[1,2,3,4,5,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46]
def seat21:List Cell:=[4,5,12,20]
def expected (i:Cell): List Cell:=if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [43] else if i=17 then [35] else if i=44 then [47] else if i=19 then [41] else if i=29 then [13] else if i=39 then [7] else if i=20 then seat21 else freeSeats
theorem firstExact : ∀i,first i=expected i:=by decide +kernel
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=43) (p17:q 17=35) (p44:q 44=47) (p19:q 19=41) (p29:q 29=13) (p39:q 39=7) (p20:q 20∈([5,13,4,20,12]:List Cell)) : fits q first:=by
 intro i
 rw [firstExact]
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
 · subst i;change q 29∈([13]:List Cell);exact List.mem_singleton.mpr p29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([7]:List Cell);exact List.mem_singleton.mpr p39
 simp only [if_neg e39]
 have vacant:q i∉([0,48,6,42,43,35,47,41,13,7]:List Cell):=by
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
 by_cases j:i=20
 · rw [if_pos j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,47,41,13,7]:List Cell) → s∈([5,13,4,20,12]:List Cell) → s∈seat21:=by decide +kernel
   exact w (q i) vacant (j.symm ▸ p20)
 · rw [if_neg j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,47,41,13,7]:List Cell) → s∈freeSeats:=by decide +kernel
   exact w (q i) vacant
end RegisteredSevenReverseFourth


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
namespace RegisteredReverseH4SevenRawPrices0First
def permittedChairs : Array (List Cell) := #[[1,2,3,4,5,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46],[43],[35],[41],[4,5,12,20],[48],[13],[6],[7],[42],[47],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,6,0,0,0,0,0,7,0,0,0,8,0,9,0,0,10,0,0,11,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[6],[5],[0,1,2],[1],[0],[4,5,6]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,2,3,0,0,1,0,0,0,0,0,4,0,0,0,0,0,5,0,0,0,4,0,1,0,0,1,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,5,0,1,6,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,5,0,5,0,0,2,0,0,5,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,822,511,3287,1023,1845,15633],#[0,(-310),4109,183,1023,713,1534],#[0,0,0,0,0,0,0],#[0,822,493,1333,1023,1845,1516],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,840,530,1351,1023,1863,1553],#[0,822,493,1333,1023,1845,1516],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,840,530,1351,1023,1863,1553],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[4566],#[4566,3745,4055,3215,3543,2722,3032],#[4585,4895,4055,4383,3562,3872,3032,3360,2539,2849,2009,2337,1516],#[6138,6448,5608,5918,5078,5406,4585,4895,4055,4383,3562,3872,3032,3360,2539,2849,2009,2337,1516],#[34862,25622,18062,12182,7982,5462,4622,4932,4092,4402,3562,3890,3069,3379,2539,2867,2046,2356,1516,1844,1023,1333,493,822,0],#[106262,88622,72662,58382,45782,34862,25622,18062,12182,7982,5462,4622,4932,4092,4402,3562,3890,3069,3379,2539,2867,2046,2356,1516,1844,1023,1333,493,822,0,840],#[247382,219662,193622,169262,146582,125582,106262,88622,72662,58382,45782,34862,25622,18062,12182,7982,5462,4622,4932,4092,4402,3562,3890,3069,3379,2539,2867,2046,2356,1516,1844,1023,1333,493,822,0,840],#[447429,409629,373509,339069,306309,275229,245829,218109,192069,167709,145029,124029,104709,87069,71109,56829,44229,33309,24069,16509,10629,6429,3909,3069,3379,2539,2867,2046,2356,1516,1844,1023,1333,493,822,0,840,3360,7560,13440,21000,30240,41160],#[707993,660113,613913,569393,526553,485393,445913,408113,371993,337553,304793,273713,244313,216593,190553,166193,143513,122513,103193,85553,69593,55313,42713,31793,22553,14993,9113,4913,2393,1553,1863,1023,1351,530,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[707993,660113,613913,569393,526553,485393,445913,408113,371993,337553,304793,273713,244313,216593,190553,166193,143513,122513,103193,85553,69593,55313,42713,31793,22553,14993,9113,4913,2393,1553,1863,1023,1351,530,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[757553,707993,660113,613913,569393,526553,485393,445913,408113,371993,337553,304793,273713,244313,216593,190553,166193,143513,122513,103193,85553,69593,55313,42713,31793,22553,14993,9113,4913,2393,1553,1863,1023,1351,530,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,(-822),(-1644),621,(-2155),(-1845),13545],#[0,(-822),74,(-2465),(-3287),(-4109),(-4931)],#[0,0,0,0,0,0,0],G7R.r39,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r39,G7R.r39,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r39,#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-13972)],#[(-13972),(-13150),(-12328),(-11507),(-10685),(-9863),(-9041)],#[(-13971),(-13150),(-12328),(-11506),(-10684),(-9863),(-9041),(-8219),(-7397),(-6576),(-5754),(-4932),(-4110)],#[(-14793),(-13971),(-13150),(-12328),(-11506),(-10684),(-9863),(-9041),(-8219),(-7397),(-6576),(-5754),(-4932),(-4110),(-3288),(-2466),(-1644),(-822),0],#[(-14793),(-13971),(-13149),(-12327),(-11506),(-10684),(-9862),(-9040),(-8219),(-7397),(-6575),(-5753),(-4932),(-4110),(-3288),(-2466),(-1644),(-822),0,840,3360,7560,13440,21000,30240],#[15447,6207,(-1353),(-7233),(-11433),(-13953),(-14793),(-13971),(-13149),(-12327),(-11506),(-10684),(-9862),(-9040),(-8219),(-7397),(-6575),(-5753),(-4932),(-4110),(-3288),(-2466),(-1644),(-822),0,840,3360,7560,13440,21000,30240],#[106167,86847,69207,53247,38967,26367,15447,6207,(-1353),(-7233),(-11433),(-13953),(-14793),(-13971),(-13149),(-12327),(-11506),(-10684),(-9862),(-9040),(-8219),(-7397),(-6575),(-5753),(-4932),(-4110),(-3288),(-2466),(-1644),(-822),0,840,3360,7560,13440,21000,30240],#[262298,232898,205178,179138,154778,132098,111098,91778,74138,58178,43898,31298,20378,11138,3578,(-2302),(-6502),(-9022),(-9862),(-9040),(-8218),(-7396),(-6575),(-5753),(-4931),(-4109),(-3288),(-2466),(-1644),(-822),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[478909,439429,401629,365509,331069,298309,267229,237829,210109,184069,159709,137029,116029,96709,79069,63109,48829,36229,25309,16069,8509,2629,(-1571),(-4091),(-4931),(-4109),(-3287),(-2465),(-1644),(-822),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[751069,701509,653629,607429,562909,520069,478909,439429,401629,365509,331069,298309,267229,237829,210109,184069,159709,137029,116029,96709,79069,63109,48829,36229,25309,16069,8509,2629,(-1571),(-4091),(-4931),(-4109),(-3287),(-2465),(-1644),(-822),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[751069,701509,653629,607429,562909,520069,478909,439429,401629,365509,331069,298309,267229,237829,210109,184069,159709,137029,116029,96709,79069,63109,48829,36229,25309,16069,8509,2629,(-1571),(-4091),(-4931),(-4109),(-3287),(-2465),(-1644),(-822),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,(-311),107,(-1407),619,(-38),38950],#[0,(-1514),(-1096),(-1407),(-2192),(-2503),(-823)],#[0,418,(-1096),584,273,(-512),(-823)],#[0,0,0,0,0,0,0],#[0,(-311),107,(-1407),619,(-38),38950],#[0,0,0,0,0,0,0],#[0,1680,1369,584,273,1954,(-823)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-4733)],#[(-4733),(-4422),(-4840),(-3326),(-5006),(-4695),(-3910)],#[(-2742),(-1957),(-1646),(-3326),(-1812),(-2230),(-1919),(-1134),(-823),(-2503),(-989),(-1407),(-1096)],#[14259,5859,819,(-861),(-550),(-2230),(-716),(-1134),(-823),(-38),273,(-1407),107,(-311),0,1680,6720,15120,26880],#[106659,81459,59619,41139,26019,14259,5859,819,(-861),(-550),(-2230),(-716),(-1134),(-823),(-38),273,(-1407),107,(-311),0,1680,6720,15120,26880,42000],#[283097,241097,202457,167177,135257,106697,81497,59657,41177,26057,14297,5897,857,(-823),857,273,584,1369,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280],#[328457,283097,241097,202457,167177,135257,106697,81497,59657,41177,26057,14297,5897,857,(-823),857,273,584,1369,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,1514,2171,145,1660,1241,41081],#[0,1514,1096,678,2192,1241,823],#[0,1514,1096,678,2192,1241,823],#[0,0,0,0,0,0,0],#[0,1514,2171,145,1660,1241,41081],#[0,0,0,0,0,0,0],#[0,1514,1096,678,2192,2264,823],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[2482],#[2482,968,1386,2337,823,1241,1659],#[2482,968,1386,2337,823,1241,1659,145,1096,1514,0,1680,6720],#[2483,968,1919,2337,823,1241,1659,145,1096,1514,0,1680,6720,15120,26880,42000,60480,82320,107520],#[44064,28944,17184,8784,3744,2064,2483,968,1919,2337,823,1241,1659,145,1096,1514,0,1680,6720,15120,26880,42000,60480,82320,107520],#[168823,136903,108343,83143,61303,42823,27703,15943,7543,2503,823,2264,2192,678,1096,1514,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[430903,378823,330103,284743,242743,204103,168823,136903,108343,83143,61303,42823,27703,15943,7543,2503,823,2264,2192,678,1096,1514,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Bonuses : Array (Array ℤ) := #[#[0,0,6135,1662,0,46784,0,0,13713,30001,38896,22770,0,0,26495,38913,79216,105256,72496,24450,5624,27646,55969,113656,139696,106936,42256,7336,36541,49504,89296,115336,82576,35041,15991,0,34384,51184,59329,43953,20433,0,0,0,39351,31957,34933,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6Credit (i v : Cell) : ℤ := ((g6Bonuses[(i.val+1)/6-1]?.getD #[])[v.val]?).getD 0
def g6Rent : Array (Array ℤ) := #[#[0,0,12015,11742,12600,60224,0,0,12873,35041,48136,34530,12600,0,15575,35553,81736,111976,81736,34530,14864,12526,48409,111976,142216,111976,48136,12376,15541,36064,81736,111976,81736,35041,15151,0,13384,36064,48409,35553,12873,0,0,0,14991,11797,17293,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,13440⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,256,511,767,1023,1279,27667],#[0,256,511,767,1023,3543,3799],#[0,2520,2776,0,0,0,0],#[0,2520,2776,3031,3287,3543,3799],#[0,3544,2776,3031,3838,3543,3799],#[0,0,0,0,0,0,0],#[0,256,511,767,1023,1279,27667]]
def a7v0Reserve : Array (Array ℤ) := #[#[6100],#[6101,5845,5589,5333,5077,4821,2302],#[8365,8109,7853,7597,5078,4822,4566,4310,4054,3798,1279,1023,767],#[8365,8109,7853,7597,5078,4822,4566,4310,4054,3798,1279,1023,767,511,256,0,2520,10080,22680],#[45398,27758,15158,7598,5078,4822,4566,4310,4054,3798,1279,1023,767,511,256,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[231787,188947,151147,118387,90667,64279,41599,23959,11359,3799,1279,1023,767,511,256,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[594667,521587,453547,390547,332587,279667,231787,188947,151147,118387,90667,64279,41599,23959,11359,3799,1279,1023,767,511,256,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,(-256),(-511),(-767),(-1023),(-1279),26711],G7R.r40,#[0,0,0,0,0,(-256),(-511)],G7R.r40,G7R.r40,#[0,0,0,0,0,0,0],#[0,(-256),(-511),(-767),(-1023),(-1279),26711]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-4349)],#[(-4349),(-4093),(-3837),(-3581),(-3326),(-3070),(-2814)],#[(-4348),(-4093),(-3837),(-3581),(-3325),(-3070),(-2814),(-2558),(-2302),(-2047),(-1791),(-1535),(-1279)],#[35973,18333,5733,(-1827),(-4347),(-4092),(-3837),(-3581),(-3325),(-3069),(-2814),(-2558),(-2302),(-2046),(-1791),(-1535),(-1279),(-1023),(-768)],#[229297,186457,148657,115897,87907,60187,37507,19867,7267,(-293),(-2813),(-2558),(-2302),(-2046),(-1790),(-1535),(-1279),(-1023),(-767),(-512),(-256),0,2520,10080,22680],#[593711,520631,452591,389591,331631,278711,230831,187991,150191,117431,89441,61721,39041,21401,8801,1241,(-1279),(-1023),(-767),(-511),(-256),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[593711,520631,452591,389591,331631,278711,230831,187991,150191,117431,89441,61721,39041,21401,8801,1241,(-1279),(-1023),(-767),(-511),(-256),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1062,(-618),819,2755,312,(-1479)],#[0,1062,(-618),819,(-861),201,(-1479)],#[0,0,0,0,0,0,0],#[0,1062,(-618),819,(-861),201,(-1479)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-1278)],#[(-1278),(-2340),(-660),(-2097),(-417),(-1479),201],#[40521,25401,13641,5241,201,(-1479),201,(-861),819,(-618),1062,0,1680],#[201801,166521,134601,106041,80841,59001,40521,25401,13641,5241,201,(-1479),201,(-861),819,(-618),1062,0,1680],#[485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320],G7R.r20,G7R.r18]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,1419,417,2683,4363,4433,4780],#[0,347,417,2683,4363,4710,4780],#[0,0,0,0,0,0,0],#[0,347,417,2683,4363,4710,4780],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[9560],#[9560,9490,9143,6877,5197,5127,4780],#[65260,46780,31660,19900,11500,6460,4780,4710,4363,2097,417,347,0],#[246700,208060,172780,140860,112300,87100,65260,46780,31660,19900,11500,6460,4780,4710,4363,2097,417,347,0],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],G7R.r20,G7R.r18]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g9Bonuses : Array (Array ℤ) := #[G7R.r19,G7R.r0,G7R.r19,G7R.r0,G7R.r0]
def g9Credit (i v : Cell) : ℤ := ((g9Bonuses[(i.val+1)/9-1]?.getD #[])[v.val]?).getD 0
def g9Rent : Array (Array ℤ) := #[G7R.r15,G7R.r0,G7R.r15,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,19100⟩
def g10Bonuses : Array (Array ℤ) := #[#[0,0,40226,50451,59875,118530,0,0,25380,58046,81639,76599,65700,0,12378,40921,97602,138341,116666,80491,71324,2920,47368,121434,162172,140497,87688,62426,0,29089,85259,125997,104322,68659,59267,0,0,33178,56021,51731,40081,0,0,0,3705,11009,25071,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10Credit (i v : Cell) : ℤ := ((g10Bonuses[(i.val+1)/10-1]?.getD #[])[v.val]?).getD 0
def g10Rent : Array (Array ℤ) := #[#[0,0,35186,37011,34675,78210,0,0,40500,68126,83319,66519,40500,0,40938,67801,119442,151781,118346,67051,39404,39880,82648,151674,184012,150577,82648,38906,42000,69409,120539,152877,119442,68659,40787,0,42000,70138,84581,68531,41761,0,0,0,38985,37889,40191,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,43680⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,(-1017),(-852),(-686),(-340),(-745),29844],#[0,800,395,741,907,1072,55],#[0,800,3230,741,3517,1072,55],#[0,800,511,741,907,1072,55]]
def a11v0Reserve : Array (Array ℤ) := #[#[109],#[110,1127,961,796,450,855,55],#[110,1127,962,796,566,855,55,1072,907,741,511,800,0],#[151255,105055,67255,37855,16855,4255,55,1072,907,741,511,800,0,4200,16800,37800,67200,105000,151200],G7R.r9]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-166),239,(-107),(-273),(-439),31001],#[0,(-166),59,(-107),(-273),15,(-150)],#[0,288,230,(-43),815,15,(-150)],#[0,(-166),(-331),(-43),(-209),(-375),(-150)]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-756)],#[(-754),(-589),(-424),(-648),(-482),(-317),(-604)],#[(-300),(-525),(-360),(-194),(-481),(-316),(-151),(-375),(-209),(-43),(-331),(-166),0],#[151050,104850,67050,37650,16650,4050,(-150),(-375),(-209),(-43),(-331),(-166),0,4200,16800,37800,67200,105000,151200],G7R.r9]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12Credit (i v : Cell) : ℤ := ((g12Bonuses[(i.val+1)/12-1]?.getD #[])[v.val]?).getD 0
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,1456,4383,3221,4383,1728,40717],#[0,(-1162),5648,3221,6160,(-889),567],#[0,1162,7096,2927,7383,1435,273]]
def a13v0Reserve : Array (Array ℤ) := #[#[3493],#[3494,2038,(-889),273,(-889),1765,2927],#[45633,20433,5313,273,1435,6475,2927,6202,1162,0,5040,20160,45360],G7R.r33]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,433,2358,1925,2358,160,40000],#[0,(-310),6738,1925,6227,(-583),(-150)],#[0,433,4097,1925,4681,160,(-150)]]
def a13v1Reserve : Array (Array ℤ) := #[#[1775],#[1775,1342,(-460),(-150),(-583),1615,1925],#[45210,20010,4890,(-150),160,4681,1925,4097,433,0,5040,20160,45360],G7R.r33]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Bonuses : Array (Array ℤ) := #[#[0,0,0,2502,1096,41416,0,0,16184,46168,62038,46168,15820,0,23415,56248,110247,143263,109644,45054,224,32710,81448,152538,180514,142149,60924,0,42736,71075,119523,147498,109133,45054,0,0,38315,63771,73851,52870,12806,0,0,0,29842,24384,21754,0,0],#[0,0,0,13404,2740,13641,0,0,31924,92970,119742,94614,33697,0,18484,102539,187599,231517,187490,93482,718,37037,136997,239442,281095,229253,118610,9751,37605,122205,204490,238328,186485,92989,0,0,68446,119923,135865,101407,31924,0,0,0,35904,36308,20201,0,0],G7R.r0]
def g14Credit (i v : Cell) : ℤ := ((g14Bonuses[(i.val+1)/14-1]?.getD #[])[v.val]?).getD 0
def g14Rent : Array (Array ℤ) := #[#[0,0,7560,12582,8656,41416,0,0,17986,55530,73920,55530,18736,0,10097,55530,117089,152625,117600,55530,10920,11832,73170,152113,187649,152625,73920,13216,9551,55530,116578,152113,117089,55530,10696,0,15210,53266,70906,53266,15722,0,0,0,6737,8839,9550,0,0],#[0,0,7560,23484,10300,13641,0,0,34220,102826,132118,104470,38257,0,5660,102315,194935,241373,197090,105602,11414,16653,129213,239218,285655,241373,133250,22967,4621,101821,193930,240368,196085,105109,10696,0,32686,101803,130345,103447,36484,0,0,0,5184,18188,9641,0,0],G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,23296⟩
def g15Bonuses : Array (Array ℤ) := #[#[0,0,48008,86792,114696,181751,0,0,31229,102536,154688,168128,165629,0,0,77263,172584,241882,238688,210913,200066,7031,100199,212904,282202,279008,234599,207657,12037,89846,184655,253954,250759,223496,212424,0,59551,131369,182771,196961,193712,0,0,0,92126,127991,160533,0,0],G7R.r0,G7R.r0]
def g15Credit (i v : Cell) : ℤ := ((g15Bonuses[(i.val+1)/15-1]?.getD #[])[v.val]?).getD 0
def g15Rent : Array (Array ℤ) := #[#[0,0,24488,33032,23976,47351,0,0,41309,89096,111008,87488,41309,0,30240,90703,162504,201562,161408,89953,28706,33911,110279,199464,238522,198368,110279,32937,28837,89846,161135,200194,160039,89096,27624,0,42751,91049,112211,89441,42512,0,0,0,28286,33911,29493,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,43680⟩
def g16Bonuses : Array (Array ℤ) := #[G7R.r16,G7R.r16,G7R.r0]
def g16Credit (i v : Cell) : ℤ := ((g16Bonuses[(i.val+1)/16-1]?.getD #[])[v.val]?).getD 0
def g16Rent : Array (Array ℤ) := #[G7R.r13,G7R.r13,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,162320⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,67694,47024,68791,164295,0,0,25711,0,2430,1,25951,0,70743,0,2503,22590,3526,1,71055,48388,2265,22152,55752,22590,2430,48388,70198,1,1992,22152,2503,0,70830,0,25951,1,2265,0,21000,0,0,0,69647,47024,59020,0,0],#[0,0,17294,6356,18391,92895,0,0,4200,0,2430,1,4951,0,20343,0,22317,52557,22317,1,20655,6868,2430,52557,82797,52557,2430,6990,19798,1,22317,52557,22317,0,20430,0,4201,1,2430,0,0,0,0,0,19247,6138,17860,0,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,65174,48100,65759,163783,0,0,32431,4200,494,3689,32159,0,68734,4711,494,13934,494,3689,68023,48885,767,13934,27374,13934,494,48734,68700,5223,494,13934,494,4200,68310,0,32943,5223,767,4711,32431,0,0,0,68149,48155,70451,0,0],#[0,0,24014,17020,24599,92383,0,0,11431,13440,19814,12929,11159,0,27574,13951,39974,63494,39974,12929,26863,17805,20087,63494,87014,63494,19814,17654,27540,14463,39974,63494,39974,13440,27150,0,11943,14463,20087,13951,11431,0,0,0,26989,17075,29291,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,18151⟩
def g18Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,56538,33584,57123,146655,0,0,15631,0,1938,1,15871,0,60677,0,8383,31574,9406,1,60117,34948,2790,30552,68352,31574,2668,34948,60612,1,7872,30552,8383,0,60404,0,15871,1,2156,0,15120,0,0,0,57797,33584,49780,0,0],#[0,0,9734,2156,10831,81135,0,0,0,0,5790,1,751,0,12783,0,32397,62070,32397,1,13095,2668,5790,61797,97917,62070,5790,2790,12238,1,32397,61797,32397,0,12870,0,1,1,5790,0,0,0,0,0,11687,1938,14500,0,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,52574,37180,53159,146143,0,0,23191,0,(-2026),(-511),22919,0,56134,511,1334,16454,1334,(-511),55423,37965,(-1753),16454,31574,16454,(-2026),37814,56100,1023,1334,16454,1334,0,55710,0,23703,1023,(-1753),511,23191,0,0,0,55549,37235,57851,0,0],#[0,0,17294,11980,17879,80623,0,0,8071,15120,23174,14609,7799,0,20854,15631,46694,71894,46694,14609,20143,12765,23447,71894,97094,71894,23174,12614,20820,16143,46694,71894,46694,15120,20430,0,8583,16143,23447,15631,8071,0,0,0,20269,12035,22571,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,15631⟩
def g20Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,9496,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,15120,0,0,0,0,0,0,19576,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Bonuses : Array (Array ℤ) := #[#[0,0,2907,8216,0,36416,0,0,20792,54534,73211,50531,15646,0,5253,54796,128474,165175,124114,48900,0,11098,76546,167609,219362,163248,71400,6406,5308,55397,125756,163296,120711,49823,699,0,17875,52199,71843,46643,4355,0,0,0,2743,6848,0,0,0],#[0,0,3270,18028,2743,10195,0,0,36095,104457,132582,102833,40011,0,699,101464,205664,254981,207877,104176,5308,14148,130818,253333,319558,254854,134042,19079,0,101311,204183,253361,201881,104345,5253,0,34718,99546,130828,96732,25480,0,0,0,0,15744,0,0,0]]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[#[0,0,7107,12039,8023,40239,0,0,17470,54534,72834,54354,17016,0,10331,55674,116752,152198,117084,54470,9770,11976,73224,151687,187132,152018,72770,11976,9785,55674,116241,151687,116572,54470,9546,0,17708,55284,72834,55104,17016,0,0,0,10028,12039,12661,0,0],#[0,0,7470,22850,9576,12828,0,0,35940,104457,133204,105466,39164,0,8014,104579,197109,243003,198630,107052,12384,19033,131503,241418,287312,242939,134727,23964,7091,104202,196221,242115,197742,106675,11783,0,35156,104184,132182,105193,38141,0,0,0,8838,21298,12661,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,16861⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,34314,15104,32597,119775,0,0,3871,0,1938,1,4111,0,35733,511,20654,56774,21166,1,35412,16468,2790,55752,101952,56774,2668,16468,35412,751,20382,55752,20654,0,35733,0,4111,751,2156,0,3360,0,0,0,32597,15104,31300,0,0],#[0,0,3014,2156,4111,66015,0,0,0,8400,20910,8401,751,0,6063,8400,58783,88950,59806,8401,6375,2668,20910,88677,136557,88950,20910,2790,5518,8401,58272,88677,58783,8400,6150,0,1,8401,20910,8400,0,0,0,0,4967,1938,7780,0,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,35774,23740,36359,119263,0,0,13111,0,1334,(-511),12839,0,39334,511,11414,29894,11414,(-511),38623,24525,1607,29894,48374,29894,1334,24374,39300,1023,11414,29894,11414,0,38910,0,13623,1023,1607,511,13111,0,0,0,38749,23795,41051,0,0],#[0,0,12254,10300,12839,65503,0,0,9751,26880,38294,26369,9479,0,15814,27391,68534,97094,68534,26369,15103,11085,38567,97094,125654,97094,38294,10934,15780,27903,68534,97094,68534,26880,15390,0,10263,27903,38567,27391,9751,0,0,0,15229,10355,17531,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,18991⟩
def g24Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,none,none,none,none,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,some g9,some g10,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,6,6,1,6,1,1,6,6,6,6,1,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,1,1,1,6,6,6,1,1],#[1,1,9,1,9,9,1,1,9,9,9,9,1,1,9,9,9,9,9,9,9,1,9,9,9,9,9,9,9,9,9,9,9,9,9,1,1,9,9,9,1,1,1,1,9,9,9,1,1],#[1,1,10,10,10,10,1,1,10,10,10,10,10,1,10,10,10,10,10,10,10,10,10,10,10,10,10,10,1,10,10,10,10,10,10,1,1,10,10,10,10,1,1,1,10,10,10,1,1],#[1,1,1,14,14,14,1,1,14,14,14,14,14,1,14,14,14,14,14,14,14,14,14,14,14,14,14,1,14,14,14,14,14,14,1,1,14,14,14,14,14,1,1,1,14,14,14,1,1],#[1,1,15,15,15,15,1,1,15,15,15,15,15,1,1,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,1,15,15,15,15,15,1,1,1,15,15,15,1,1],#[1,1,16,16,16,16,1,1,16,16,16,16,16,1,16,16,16,16,16,16,1,16,16,16,16,16,16,16,16,16,16,16,16,16,1,1,16,16,16,16,16,1,1,1,1,16,1,1,1],#[1,1,17,17,17,17,1,1,17,1,17,17,17,1,17,1,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,1,17,1,17,17,17,1,17,1,1,1,17,17,17,1,1],#[1,1,19,19,19,19,1,1,19,1,19,19,19,1,19,1,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,1,19,1,19,19,19,1,19,1,1,1,19,19,19,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,21,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,22,22,1,22,1,1,22,22,22,22,22,1,22,22,22,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,22,22,1,1,1,22,22,1,1,1],#[1,1,23,23,23,23,1,1,23,1,23,23,23,1,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,1,23,23,23,1,23,1,1,1,23,23,23,1,1],#[1,1,1,14,14,14,1,1,14,14,14,14,14,1,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,1,1,14,14,14,14,14,1,1,1,14,14,14,1,1],#[1,1,17,17,17,17,1,1,17,1,17,17,17,1,17,1,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,1,17,1,17,17,17,1,1,1,1,1,17,17,17,1,1],#[1,1,19,19,19,19,1,1,1,1,19,19,19,1,19,1,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,1,19,1,19,19,19,1,1,1,1,1,19,19,19,1,1],#[1,1,22,22,22,22,1,1,22,22,22,22,22,1,22,22,22,22,22,22,22,22,22,22,22,22,22,22,1,22,22,22,22,22,22,1,22,22,22,22,22,1,1,1,1,22,1,1,1],#[1,1,23,23,23,23,1,1,1,23,23,23,23,1,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,23,23,23,1,1,1,1,23,23,23,1,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,1,0,0,2,3,0,0,0,4,5,6,7,0,8,0,9,10,11,0,0,0,2,12,0,0,0,6,0,13,0,0,0,14,0,0,0,0,0,15,0,16,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g6Credit,fun _ _ => 0,fun _ _ => 0,g9Credit,g10Credit,fun _ _ => 0,g12Credit,fun _ _ => 0,g14Credit,g15Credit,g16Credit,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[578668,598828,605548,634621,612102,720884,622587,709360,680911,761951,617864,879060,615649,766318,818453,883825,606043,889980,610243,900900,817484,766435,627043,1519560,612102,666219,680911,865475,578668,1075620,578668,883825,709099,665683,734654,1534680,578668,675763,696166,1031940,578668,1549800,578668,865565,933660,704323,578668,1701000,622587] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-9333),(-200669),(-251762),(-200084),0,0,0,(-301451),(-431742),(-469468),(-432253),(-301724),0,(-197109),(-431231),(-537508),(-558088),(-537508),(-432254),(-197819),(-250978),(-469195),(-558088),(-578668),(-558088),(-469468),(-251128),(-197143),(-430720),(-537508),(-558088),(-537508),(-431742),(-197532),0,(-300940),(-430719),(-469195),(-431231),(-301451),0,0,0,(-197693),(-251707),(-195391),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFourth
theorem entranceExactly : ∀j,GridPrices.RegisteredReverseH4SevenRawPrices0First.allowed j=first j:=by decide +kernel
end RegisteredSevenReverseFourth

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,4,12,20,27],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[2,3,4,11,12,21,29,33,36,37,39,40,45],[21,28,36,44],[43],[2,3,4,20,27,34],[14,21],[20,27,34,44,45,46],[35],[9,10,11,15,19,22,26,29,33,37,38,39],[41],[4,5,20],[2,4,14,20,27,28,34,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[1,2,4,20,34],[13],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[7],[42],[1,2,4,14,20,28,34,44,46],[47],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,4,10,4,11,12,13,2,14,15,16,17,18,19,20,4,21,8,22,0,23,0,13,7,24,7,25,0,24,7,26,0,27,0,28,29,30,0,31,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
end RegisteredReverseH4SevenRawPrices0Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
def nextRoom : ℤ := 7646
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈RegisteredReverseH4SevenRawPrices0Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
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
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
theorem sparseTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have t : ∀j:Fin 25,∀b,directTag book j.val b=true:=by decide +kernel
  exact t ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
def paidAndAdmissible (i s:Cell) : Bool := (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈RegisteredReverseH4SevenRawPrices0Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))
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
theorem bothAtPhysicalSeat (i s:Cell) (hs:s∈allowed i) : (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈RegisteredReverseH4SevenRawPrices0Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))=true := by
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
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices0First
theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈RegisteredReverseH4SevenRawPrices0Terminal.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed RegisteredReverseH4SevenRawPrices0Terminal.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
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
end RegisteredReverseH4SevenRawPrices0First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,4,12,20,27],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[2,3,4,11,12,21,29,33,36,37,39,40,45],[21,28,36,44],[43],[2,3,4,20,27,34],[14,21],[20,27,34,44,45,46],[35],[9,10,11,15,19,22,26,29,33,37,38,39],[41],[4,5,20],[2,4,14,20,27,28,34,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[1],[13],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[7],[42],[2,4,14,20,28,34,44,46],[47],[2,3,4,8,12,14,20,21,27,28,34,36,40,44,45],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,4,10,4,11,12,13,2,14,15,16,17,18,19,20,4,21,8,22,0,23,0,13,7,24,7,25,0,24,7,26,0,27,0,28,29,30,0,31,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1,2,3],[0,1,2,3,4,5,6],[0,1,3,4,5,6],[3,4,5,6],[6],[0,2,3,4],[2,3],[2,3,4,6],[5],[0,2],[0,2,3,4,5,6],[0],[1],[0,2,4,6],[2,3,4,5,6],[0,1,2,3,4,5],[0,1,2],[4,5,6]]
def viewRow : Array ℕ := #[0,1,1,2,2,3,2,4,5,6,2,7,2,8,9,10,1,11,1,11,12,13,1,7,2,4,5,14,0,15,0,10,4,4,4,14,0,4,4,15,0,7,0,16,7,4,0,14,2,0,1,1,2,2,17,2,4,18,19,2,15,2,10,14,10,1,14,1,7,20,13,1,7,2,4,18,15,0,7,0,10,4,4,4,7,0,4,4,14,0,14,0,16,11,4,0,14,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 143*((u:ℤ)-3),fun k u => 0+(-143)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,602,2124,286,518,15083],#[0,840,1072,563,795,1358,518],#[0,0,0,0,0,0,0],#[0,0,0,(-508),(-277),0,(-554)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,3315,(-277),0,(-554)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,1072,0,795,0,518],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[250],#[(-590),250,(-313),(-545),(-36),(-268),(-1108)],#[(-590),250,(-313),(-544),(-36),(-268),(-1108),(-268),(-831),(-1062),(-554),(-785),(-277)],#[29650,20410,12850,6970,2770,250,(-590),250,(-313),(-544),(-36),(-268),(-1108),(-268),(-831),(-1062),(-554),(-785),(-277)],#[120924,101604,83964,68004,53724,41124,30204,20964,13404,7524,3324,804,(-36),804,241,1081,518,286,(-554),286,(-277),563,0,840,3360],#[242724,215004,188964,164604,141924,120924,101604,83964,68004,53724,41124,30204,20964,13404,7524,3324,804,(-36),804,241,1081,518,286,(-554),286,(-277),563,0,840,3360,7560],#[444324,406524,370404,335964,303204,272124,242724,215004,188964,164604,141924,120924,101604,83964,68004,53724,41124,30204,20964,13404,7524,3324,804,(-36),804,241,1081,518,286,(-554),286,(-277),563,0,840,3360,7560],#[444324,406524,370404,335964,303204,272124,242724,215004,188964,164604,141924,120924,101604,83964,68004,53724,41124,30204,20964,13404,7524,3324,804,(-36),804,241,1081,518,286,(-554),286,(-277),563,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[706958,659078,612878,568358,525518,484358,444878,407078,370958,336518,303758,272678,243278,215558,189518,165158,142478,121478,102158,84518,68558,54278,41678,30758,21518,13958,8078,3878,1358,518,1358,795,1635,1072,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[706958,659078,612878,568358,525518,484358,444878,407078,370958,336518,303758,272678,243278,215558,189518,165158,142478,121478,102158,84518,68558,54278,41678,30758,21518,13958,8078,3878,1358,518,1358,795,1635,1072,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[756518,706958,659078,612878,568358,525518,484358,444878,407078,370958,336518,303758,272678,243278,215558,189518,165158,142478,121478,102158,84518,68558,54278,41678,30758,21518,13958,8078,3878,1358,518,1358,795,1635,1072,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-180),630,(-983),(-751),13529],#[0,1168,(-803),(-983),(-1606),(-1786),(-2409)],#[0,0,0,0,0,0,0],#[0,0,0,(-180),(-803),0,(-1606)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-180),(-803),0,(-1606)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,(-803),0,(-1606),0,(-2409)],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-4195)],#[(-4818),(-4195),(-4015),(-3392),(-3212),(-2589),(-2409)],#[(-4818),(-4195),(-4015),(-3392),(-3212),(-2589),(-2409),(-1786),(-1606),(-983),(-803),(-180),0],#[(-4781),(-4818),(-4195),(-4015),(-3392),(-3212),(-2589),(-2409),(-1786),(-1606),(-983),(-803),(-180),0,840,3360,7560,13440,21000],#[16985,9425,3545,(-655),(-3175),(-4015),(-3175),(-3212),(-2589),(-2409),(-1786),(-1606),(-983),(-803),(-180),0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[97625,79985,64025,49745,37145,26225,16985,9425,3545,(-655),(-3175),(-4015),(-3175),(-3212),(-2589),(-2409),(-1786),(-1606),(-983),(-803),(-180),0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[238745,211025,184985,160625,137945,116945,97625,79985,64025,49745,37145,26225,16985,9425,3545,(-655),(-3175),(-4015),(-3175),(-3212),(-2589),(-2409),(-1786),(-1606),(-983),(-803),(-180),0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[268145,238745,211025,184985,160625,137945,116945,97625,79985,64025,49745,37145,26225,16985,9425,3545,(-655),(-3175),(-4015),(-3175),(-3212),(-2589),(-2409),(-1786),(-1606),(-983),(-803),(-180),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[481431,441951,404151,368031,333591,300831,269751,240351,212631,186591,162231,139551,118551,99231,81591,65631,51351,38751,27831,18591,11031,5151,951,(-1569),(-2409),(-1569),(-1606),(-766),(-803),37,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[753591,704031,656151,609951,565431,522591,481431,441951,404151,368031,333591,300831,269751,240351,212631,186591,162231,139551,118551,99231,81591,65631,51351,38751,27831,18591,11031,5151,951,(-1569),(-2409),(-1569),(-1606),(-766),(-803),37,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[753591,704031,656151,609951,565431,522591,481431,441951,404151,368031,333591,300831,269751,240351,212631,186591,162231,139551,118551,99231,81591,65631,51351,38751,27831,18591,11031,5151,951,(-1569),(-2409),(-1569),(-1606),(-766),(-803),37,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,1642,(-850),1642,(-1200),38565],#[0,0,0,0,(-1680),(-850),3059],#[0,0,0,830,0,0,0],#[0,0,0,0,0,0,0],#[0,0,1642,(-850),1642,(-1200),38565],#[0,0,0,0,0,0,0],#[0,(-1181),(-351),(-2031),(-107),(-2880),(-2050)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-3731)],#[(-5410),(-3731),(-4561),(-2881),(-3711),(-2530),(-2861)],#[(-2420),(-3250),(-4080),(-2900),(-3730),(-2051),(-2881),(-1201),(-2031),(-850),(-1181),0,1680],#[11870,3470,(-1570),(-3250),(-4080),(-2900),(-3730),(-2050),(-2881),(-1201),(-2031),(-850),(-1181),0,1680,6720,15120,26880,42000],#[104270,79070,57230,38750,23630,11870,3470,(-1570),(-3250),(-4080),(-2900),(-3730),(-2050),(-2881),(-1201),(-2031),(-850),(-1181),0,1680,6720,15120,26880,42000,60480],#[281870,239870,201230,165950,134030,105470,80270,58430,39950,24830,13070,4670,(-370),(-2050),(-2880),(-1200),(-2031),(-351),(-1181),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280],#[327230,281870,239870,201230,165950,134030,105470,80270,58430,39950,24830,13070,4670,(-370),(-2050),(-2880),(-1200),(-2031),(-351),(-1181),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,(-25),(-625),(-25),(-751),38729],#[0,474,(-126),0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,(-25),(-625),(-25),(-751),38729],#[0,0,0,0,0,0,0],#[0,4168,(-126),(-726),828,(-852),(-877)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-1502)],#[(-1603),(-1502),(-1477),(-877),(-1351),(-751),(-726)],#[(-1603),(-1502),(-1477),(-877),(-1351),(-751),(-726),(-625),(-25),0,1680,6720,15120],#[(-1603),(-1502),(-1477),(-877),(-1351),(-751),(-726),(-625),(-25),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[40372,25252,13492,5092,52,(-1628),(-1603),(-1502),(-1477),(-877),(-1351),(-751),(-726),(-625),(-25),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[167123,135203,106643,81443,59603,41123,26003,14243,5843,803,(-877),(-852),828,(-726),(-126),1554,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[429203,377123,328403,283043,241043,202403,167123,135203,106643,81443,59603,41123,26003,14243,5843,803,(-877),(-852),828,(-726),(-126),1554,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Bonuses : Array (Array ℤ) := #[#[0,0,0,1088,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2362,0,0,0,0,0,0,4725,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6Credit (i v : Cell) : ℤ := ((g6Bonuses[(i.val+1)/6-1]?.getD #[])[v.val]?).getD 0
def g6Rent : Array (Array ℤ) := #[#[0,0,0,5288,6720,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,5722,0,0,0,0,0,0,3885,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,7560⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,866,(-132),551,(-263),26902],#[0,0,(-132),551,2839,0,0],#[0,0,840000,0,0,0,0],#[0,0,0,0,0,0,0],#[0,3923,4808,5491,4677,5359,4545],#[0,0,0,0,0,0,0],#[0,0,866,(-132),551,(-263),26902]]
def a7v0Reserve : Array (Array ℤ) := #[#[4832],#[7121,4833,4150,4964,4281,5095,2576],#[44602,26962,14362,6802,4282,5096,4413,5227,4545,2257,(-263),551,(-132)],#[44602,26962,14362,6802,4282,5096,4413,5227,4545,2257,(-263),551,(-132),866,0,2520,10080,22680,40320],#[44602,26962,14362,6802,4282,5096,4413,5227,4545,2257,(-263),551,(-132),866,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[231022,188182,150382,117622,89902,62737,40057,22417,9817,2257,(-263),551,(-132),866,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[593902,520822,452782,389782,331822,278902,231022,188182,150382,117622,89902,62737,40057,22417,9817,2257,(-263),551,(-132),866,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,866,(-844),63,(-751),26129],#[0,0,0,907,(-803),0,(-1647)],#[0,0,0,0,0,(-1710),840000],#[0,0,0,0,0,0,0],#[0,907,93,1000,1394,5125,(-1554)],#[0,0,0,0,0,0,0],#[0,0,866,(-844),63,(-751),26129]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-4045)],#[(-5755),(-4045),(-4911),(-3201),(-4108),(-3294),(-4201)],#[36305,18665,6065,(-1495),(-4015),(-3201),(-4108),(-2398),(-3264),(-1554),(-2461),(-1647),(-2554)],#[185855,148055,115295,87575,60695,38015,20375,7775,215,(-2305),(-1491),(-2398),(-688),(-1554),156,(-751),63,(-844),866],#[228695,185855,148055,115295,87575,60695,38015,20375,7775,215,(-2305),(-1491),(-2398),(-688),(-1554),156,(-751),63,(-844),866,0,2520,10080,22680,40320],#[593129,520049,452009,389009,331049,278129,230249,187409,149609,116849,89129,62249,39569,21929,9329,1769,(-751),63,(-844),866,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[593129,520049,452009,389009,331049,278129,230249,187409,149609,116849,89129,62249,39569,21929,9329,1769,(-751),63,(-844),866,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Bonuses : Array (Array ℤ) := #[#[0,0,1,0,0,0,0,0,1,0,0,0,0,0,13389,0,0,0,0,0,2897,1400,0,0,0,0,0,0,6366,0,0,0,0,0,6257,0,2692,0,0,0,1784,0,0,0,8810,8759,12170,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3823,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,165,0,0,0],G7R.r0,G7R.r0]
def g8Credit (i v : Cell) : ℤ := ((g8Bonuses[(i.val+1)/8-1]?.getD #[])[v.val]?).getD 0
def g8Rent : Array (Array ℤ) := #[#[0,0,0,1377,3575,0,0,0,0,0,0,0,3057,0,10028,0,0,0,0,0,2594,(-393),0,0,0,0,0,1265,3005,0,0,0,0,0,5842,0,(-781),0,0,0,1369,0,0,0,1977,(-56),5035,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5391,0,0,0,0,0,0,3248,0,0,0,0,0,0,0,0,0,(-6530),(-2008),(-3472),0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1568,0,0,0,0,0,0,3248,0,0,0,0,0,0,0,0,0,(-6530),(-1843),(-3472),0,0],G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,1455⟩
def g9Bonuses : Array (Array ℤ) := #[G7R.r29,G7R.r0,G7R.r29,G7R.r0,G7R.r0]
def g9Credit (i v : Cell) : ℤ := ((g9Bonuses[(i.val+1)/9-1]?.getD #[])[v.val]?).getD 0
def g9Rent : Array (Array ℤ) := #[G7R.r26,G7R.r0,G7R.r26,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,4995⟩
def g10Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10Credit (i v : Cell) : ℤ := ((g10Bonuses[(i.val+1)/10-1]?.getD #[])[v.val]?).getD 0
def g10Rent : Array (Array ℤ) := #[G7R.r21,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,6720⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,1522,(-315),1207,(-660),30705],#[0,0,(-315),1207,(-630),892,(-976)],#[0,1553,3045,1207,4837,892,(-915)],#[0,0,(-315),0,(-630),0,(-976)]]
def a11v0Reserve : Array (Array ℤ) := #[#[(-84)],#[(-1952),(-84),(-1606),231,(-1291),577,(-976)],#[(-1891),(-84),(-1545),231,(-1230),577,(-976),892,(-630),1207,(-315),1553,0],#[150224,104024,66224,36824,15824,3224,(-976),3224,(-630),3570,(-315),3885,0,4200,16800,37800,67200,105000,151200],G7R.r9]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,1522,(-630),719,(-751),30329],#[0,0,(-630),719,(-1261),89,(-1606)],#[0,1350,(-51),1004,2436,374,(-1606)],#[0,0,(-630),0,(-976),0,(-1606)]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-1518)],#[(-3497),(-1517),(-2867),(-887),(-2237),(-541),(-1891)],#[(-3212),(-1232),(-2582),(-602),(-2236),(-256),(-1606),374,(-976),720,(-630),1350,0],#[149594,103394,65594,36194,15194,2594,(-1606),2594,(-976),3224,(-630),3570,0,4200,16800,37800,67200,105000,151200],G7R.r9]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12Credit (i v : Cell) : ℤ := ((g12Bonuses[(i.val+1)/12-1]?.getD #[])[v.val]?).getD 0
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,1747,0,0,0,0,855,2467,0,4740,0,0,0,2122,0,0,0,1320,41872,0,285,0,0,3464,337,0,0,0,0,810,907,0,0,0,0,0,41730,0,0,0],#[0,0,0,3360,10612,0,0,0,0,7260,0,6457,855,0,18369,6772,0,0,0,7627,9899,2647,0,0,0,0,0,4072,12239,6457,0,0,0,7312,13133,0,0,7912,0,7109,0,0,0,0,7613,3645,12852,0,0],#[0,0,0,285,3464,0,0,0,3645,0,0,0,3554,0,12362,0,0,0,0,0,2467,0,0,0,0,0,0,0,6232,0,0,0,0,0,5700,0,3982,0,0,0,0,0,0,0,1320,0,5704,0,0]]
def g13Credit (i v : Cell) : ℤ := ((g13Bonuses[(i.val+1)/13-1]?.getD #[])[v.val]?).getD 0
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3293),(-803),0,0,0,0,(-1051),0,(-1051),(-751),0,0,(-3518),0,0,0,(-4269),35211,0,(-315),(-1051),0,(-1051),(-1066),0,0,0,(-263),(-4493),(-1066),0,0,0,0,0,35272,0,0,0],#[0,0,0,2624,9239,0,0,0,(-803),6757,0,5954,(-699),0,18369,6757,0,0,0,6006,8526,2399,0,0,0,0,0,1648,11069,6442,0,0,0,5691,11497,0,(-1066),6494,0,5691,(-1869),0,0,0,8962,1709,11216,0,0],#[0,0,0,(-451),2661,0,0,0,(-233),0,0,0,(-699),0,12362,0,0,0,0,0,1664,(-248),0,0,0,0,0,(-1854),5062,0,0,0,0,0,4634,0,(-496),0,0,0,(-1869),0,0,0,2669,(-1366),4638,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,(-2920)⟩
def g14Bonuses : Array (Array ℤ) := #[#[0,0,0,74572,50137,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g14Credit (i v : Cell) : ℤ := ((g14Bonuses[(i.val+1)/14-1]?.getD #[])[v.val]?).getD 0
def g14Rent : Array (Array ℤ) := #[#[0,0,0,102292,100537,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100800,0,0,0,0,0,0,103320,0,0,0,0,0,0,100800,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,113400⟩
def g15Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0]
def g15Credit (i v : Cell) : ℤ := ((g15Bonuses[(i.val+1)/15-1]?.getD #[])[v.val]?).getD 0
def g15Rent : Array (Array ℤ) := #[G7R.r14,G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,13440⟩
def g16Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,164,0,0,0],G7R.r0,G7R.r0]
def g16Credit (i v : Cell) : ℤ := ((g16Bonuses[(i.val+1)/16-1]?.getD #[])[v.val]?).getD 0
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5913,9437,5913,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5913,9273,5913,0,0],G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,12633⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,1,630,0,1381,1,0,0,0,0,0,0,0,0,0,1,893,0,1696,1,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,4201,1,1,1,5056,0,0,1,0,0,0,1,0,4200,0,0,0,0,0,4200,0,1,0,0,0,1,0,0,4201,1,1,1,4201,0,0,0,0,4486,0,0,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-4973),(-803),0,0,0,0,(-6091),0,(-6091),(-751),0,0,(-5198),0,0,0,(-5949),0,0,(-315),(-6091),0,(-6091),(-1066),0,0,0,(-263),(-6173),(-1066),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-907),1613,6720,810,(-803),0,0,1613,0,0,0,862,0,3975,6495,0,0,0,5744,3224,0,1298,0,0,0,547,0,0,(-1170),1350,5520,547,(-1973),0,0,0,0,3285,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,546⟩
def g18Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,1,286,1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,1,1,3361,1,856,0,0,1,0,0,0,1,0,0,3360,0,0,0,3360,0,0,1,0,0,0,1,0,0,1,1,3361,1,1,0,0,0,0,286,0,0,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3293),(-803),0,0,0,0,0,0,0,(-751),0,0,(-3518),0,0,0,(-4269),0,0,(-315),0,0,0,(-1066),0,0,0,(-263),(-4493),(-1066),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-3427),4133,10920,3330,(-3323),0,0,4133,0,0,0,3382,0,(-225),10695,0,0,0,9944,(-976),0,3818,0,0,0,3067,0,0,(-3690),3870,9720,3067,(-4493),0,0,0,0,(-915),0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,3066⟩
def g20Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Bonuses : Array (Array ℤ) := #[G7R.r38,G7R.r0]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[G7R.r22,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,12680,0,0,0,0,0,0,0,0,0,0,0,0,5880,2133,0,0,0,0,0,9994,0,0,0,0,0,12258,0,0,0,1036,2793,0,0,0],#[0,0,0,0,1036,0,0,0,0,0,0,0,0,0,9994,0,0,0,0,0,2133,0,0,0,0,0,0,0,0,0,0,0,0,0,12680,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,3402,0,0,0,0,0,0,0,0,0,11587,0,0,0,0,0,3350,0,0,0,0,0,0,5030,4603,0,0,0,0,0,6636,0,0,0,0,0,10213,0,0,0,3471,4948,6355,0,0],#[0,0,0,0,3920,0,0,0,0,0,0,0,0,0,9713,0,0,0,0,0,3885,0,0,0,0,0,0,0,3005,0,0,0,0,0,7448,0,0,0,0,0,0,0,0,0,2953,0,6355,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,6355⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,1,1,286,1,4268,0,0,1,0,0,0,53,0,0,0,0,0,0,0,0,0,856,0,0,0,1,0,0,4268,908,1,1,3361,0,0,0,0,0,0,0,0],#[0,0,1,1,4126,0,0,0,1,0,0,0,856,0,12453,0,0,0,0,0,3361,0,0,0,0,0,0,0,5468,0,0,0,0,0,6647,0,1,0,0,0,1,0,0,0,3309,286,0,0,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-9240),(-9173),(-10043),3464,0,0,(-9240),0,0,0,(-9991),0,0,(-9398),0,0,0,(-10149),0,0,(-9555),0,0,0,(-10306),0,0,3097,(-9503),(-10373),(-10306),2294,0,0,0,0,0,0,0,0],#[0,0,0,67,3322,0,0,0,0,0,0,0,104,0,12452,0,0,0,0,0,2609,(-158),0,0,0,0,0,(-909),5152,0,0,0,0,0,5580,0,(-263),0,0,0,(-1066),0,0,0,3045,(-848),0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,(-1067)⟩
def g24Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,some a11v0,some a11v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,none,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,6,1,1,1,1,1,1,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,8,1,1,1,1,1,8,1,1,1,1,1,8,1,1,1,1,1,8,8,1,1,1,1,1,1,8,1,1,1,1,1,8,1,8,1,1,1,8,1,1,1,8,8,8,1,1],#[1,1,1,1,9,1,1,1,1,1,1,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,1,1,1,9,1,1,1,9,1,9,9,1,1,1,1,9,1,1,1],#[1,1,1,1,1,1,1,1,1,1,13,1,1,1,1,13,13,1,13,1,1,1,13,1,1,1,13,13,1,13,1,1,13,13,1,1,1,1,13,13,1,1,1,1,1,13,1,1,1],#[1,1,1,14,14,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,1,1,1],#[1,1,1,1,1,1,1,1,1,17,17,17,1,1,1,17,17,1,17,17,1,1,1,1,1,1,1,1,1,17,17,1,17,17,1,1,1,17,17,17,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,19,19,19,1,1,1,19,1,1,1,19,1,1,1,1,1,1,1,1,1,19,1,1,1,19,1,1,1,19,19,19,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,21,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,22,1,1,1,1,1,1,1,1,1,1,1,1,22,22,1,1,1,1,1,22,1,1,1,1,1,22,1,1,1,22,22,1,1,1],#[1,1,1,1,1,1,1,1,23,23,23,23,23,1,1,23,1,1,1,23,1,1,1,1,1,1,1,1,1,23,1,1,1,23,1,1,23,23,23,23,23,1,1,1,1,1,1,1,1],#[1,1,1,13,13,1,1,1,1,13,1,13,13,1,13,13,1,1,1,13,13,13,1,1,1,1,1,13,13,13,1,1,1,13,13,1,1,13,1,13,1,1,1,1,13,13,13,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,1,1,1],#[1,1,1,17,1,1,1,1,17,17,17,17,17,1,1,17,1,1,1,17,1,17,1,1,1,1,1,17,1,17,1,1,1,17,1,1,17,17,17,17,17,1,1,1,1,17,1,1,1],#[1,1,1,19,1,1,1,1,19,19,19,19,19,1,1,19,1,1,1,19,1,1,19,1,1,1,19,1,1,19,1,1,1,19,1,1,19,19,19,19,19,1,1,1,1,19,1,1,1],#[1,1,1,13,13,1,1,1,13,1,1,1,13,1,13,1,1,1,1,1,13,1,1,1,1,1,1,1,13,1,1,1,1,1,13,1,13,1,1,1,1,1,1,1,13,1,13,1,1],#[1,1,1,1,22,1,1,1,1,1,1,1,1,1,22,1,1,1,1,1,22,1,1,1,1,1,1,1,1,1,1,1,1,1,22,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,23,23,23,1,1,1,23,1,1,1,23,1,23,1,1,1,1,1,23,1,1,1,1,1,1,1,23,1,1,1,1,1,23,1,23,1,1,1,23,1,1,1,23,23,1,1,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,1,0,2,3,0,0,0,4,5,0,6,7,0,8,0,9,10,11,0,0,12,3,0,0,0,0,13,0,14,0,0,0,15,16,0,0,0,0,17,0,18,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g6Credit,fun _ _ => 0,g8Credit,g9Credit,g10Credit,fun _ _ => 0,g12Credit,g13Credit,g14Credit,g15Credit,g16Credit,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[389823,409983,416846,444814,421680,524193,432478,519300,483625,535660,428935,878774,419012,667464,591771,617236,410612,889551,419012,900900,3147670,569873,426572,1519989,421680,476169,483625,857220,389823,1076049,389823,617236,519909,462625,545270,1535109,389823,473545,503334,1031940,389823,1549371,389823,669870,933946,503852,389823,1700571,432478] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-11903),(-61525),(-9130),(-2331354),0,0,(-110732),(-240512),(-279505),(-241315),(-110627),0,0,(-240512),(-348663),(-369243),(-348663),(-241263),(-9841),(-61750),(-279730),(-369243),(-389823),(-369243),(-280480),(-62499),(-7300),(-240827),(-348663),(-369243),(-348663),(-241577),(-6871),0,(-110995),(-240775),(-280705),(-241578),(-111797),0,0,0,(-9407),(-62440),(-7152),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,16,18,22,26,30,32,38],[9,11,15,19,22,26,27,29,33,37,38,39,45],[10,15,16,18,19,22,26,27,29,30,32,33,38,45],[3,4,12],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[2,3,4,8,12,27],[3,12,21,36],[28,36,44],[43],[9,11,15,19,26,29,30,33,37,38,39],[20,27,34],[14,21],[20,34,44,45,46],[9,10,11,15,16,19,22,26,29,30,33,37,38,39],[35],[9,10,11,15,19,22,26,29,33,37,38,39],[41],[5],[2,4,20,44,46],[48],[8,12,36,40],[1],[13],[20,27,34,44,45,46],[2,3,4,8,12,20,21,27,28,34,36,40,45],[2,4,8,12,20,21,28,36,40,44,45,46],[6],[3,8,9,11,12,15,19,21,27,29,33,36,37,39,40,45],[2,3,21,27,40,44,45],[7],[42],[2,4,28,44,46],[47],[2,3,8,12,21,27,36,40,45],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,6,10,11,12,13,14,15,16,17,18,19,20,17,21,4,22,8,23,0,24,0,25,26,17,27,28,0,29,30,31,0,32,0,33,34,35,0,36,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[2,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1],[0,1,3],[0,1,3,5],[4,5,6],[6],[2,3],[2,4,6],[5],[0],[0,2,6],[1,5],[1],[2,3,4,6],[0,1,2,3,4,5,6],[0,3,5,6],[0,4,6],[0,1,3,5,6],[3,4,5],[0,1,2],[0,2,3,5,6],[0,2,4],[0,1,2,3,5,6]]
def viewRow : Array ℕ := #[0,1,2,3,3,4,3,5,6,7,3,8,2,0,9,10,2,11,2,11,12,13,2,8,3,14,6,12,0,15,0,16,17,2,17,12,0,17,18,15,0,8,0,19,8,20,0,12,3,0,1,2,3,3,21,3,3,6,22,3,15,2,8,12,16,2,12,2,8,11,10,2,8,3,14,6,15,0,8,0,16,17,2,17,8,0,17,23,12,0,12,0,24,11,25,0,12,3]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 104*((u:ℤ)-3),fun k u => 0+(-104)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 421*((u:ℤ)-3),fun k u => 0+(-421)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,364,1080,353,11,840000],#[0,364,0,353,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,(-11),0,(-22)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,331,(-11),0,(-22)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,11,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[331],#[(-44),331,(-33),309,(-22),320,(-44)],#[(-44),796,(-33),309,(-22),320,(-44),331,(-33),309,(-22),320,(-11)],#[30196,20956,13396,7516,3316,796,(-44),796,(-33),309,(-22),320,(-44),331,(-33),309,(-22),320,(-11)],#[120938,101618,83978,68018,53738,41138,30218,20978,13418,7538,3338,818,(-22),818,(-11),331,0,342,(-22),818,(-11),331,0,840,3360],#[242738,215018,188978,164618,141938,120938,101618,83978,68018,53738,41138,30218,20978,13418,7538,3338,818,(-22),818,(-11),331,0,342,(-22),818,(-11),331,0,840,3360,7560],#[444338,406538,370418,335978,303218,272138,242738,215018,188978,164618,141938,120938,101618,83978,68018,53738,41138,30218,20978,13418,7538,3338,818,(-22),818,(-11),331,0,342,(-22),818,(-11),331,0,840,3360,7560],#[444338,406538,370418,335978,303218,272138,242738,215018,188978,164618,141938,120938,101618,83978,68018,53738,41138,30218,20978,13418,7538,3338,818,(-22),818,(-11),331,0,342,(-22),818,(-11),331,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,11,851,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,11,851,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,11,851,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,342,638,(-157),(-498),840000],#[0,0,(-840),(-498),14,(-997),(-1837)],#[0,0,0,0,0,0,0],#[0,0,0,342,(-498),0,(-997)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,342,(-498),0,(-997)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,(-498),0,(-997),0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-2492)],#[(-3332),(-2492),(-2834),(-1994),(-2335),(-1495),(-1837)],#[(-2991),(-2151),(-2492),(-1652),(-1994),(-1154),(-1495),(-655),(-997),(-157),(-498),342,0],#[(-2151),(-2991),(-2151),(-2492),(-1652),(-1994),(-1154),(-1495),(-655),(-997),(-157),(-498),342,0,840,3360,7560,13440,21000],#[39166,28246,19006,11446,5566,1366,(-1154),(-1994),(-1154),(-1495),(-655),(-997),(-157),(-498),342,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[139966,118966,99646,82006,66046,51766,39166,28246,19006,11446,5566,1366,(-1154),(-1994),(-1154),(-1495),(-655),(-997),(-157),(-498),342,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[301246,270166,240766,213046,187006,162646,139966,118966,99646,82006,66046,51766,39166,28246,19006,11446,5566,1366,(-1154),(-1994),(-1154),(-1495),(-655),(-997),(-157),(-498),342,0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[334006,301246,270166,240766,213046,187006,162646,139966,118966,99646,82006,66046,51766,39166,28246,19006,11446,5566,1366,(-1154),(-1994),(-1154),(-1495),(-655),(-997),(-157),(-498),342,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[566843,524003,482843,443363,405563,369443,335003,302243,271163,241763,214043,188003,163643,140963,119963,100643,83003,67043,52763,40163,29243,20003,12443,6563,2363,(-157),(-997),(-157),(-498),342,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[859163,806243,755003,705443,657563,611363,566843,524003,482843,443363,405563,369443,335003,302243,271163,241763,214043,188003,163643,140963,119963,100643,83003,67043,52763,40163,29243,20003,12443,6563,2363,(-157),(-997),(-157),(-498),342,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[859163,806243,755003,705443,657563,611363,566843,524003,482843,443363,405563,369443,335003,302243,271163,241763,214043,188003,163643,140963,119963,100643,83003,67043,52763,40163,29243,20003,12443,6563,2363,(-157),(-997),(-157),(-498),342,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,(-934),(-1962),(-934),(-2846),840000],#[0,0,0,0,0,(-1028),(-884)],#[0,0,0,840000,0,0,0],#[0,0,0,0,0,0,0],#[0,0,(-934),(-1962),(-934),(-2846),840000],#[0,0,0,0,0,0,0],#[0,144,(-884),(-1818),(-956),(-3781),(-4808)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-4809)],#[(-5836),(-4809),(-3874),(-2846),(-2990),(-1962),(-1028)],#[(-5974),(-7654),(-6627),(-6770),(-5743),(-4808),(-3781),(-2846),(-1818),(-1962),(-934),0,1680],#[7466,(-934),(-5974),(-7654),(-6627),(-6770),(-5743),(-4808),(-3781),(-2846),(-1818),(-1962),(-934),0,1680,6720,15120,26880,42000],#[99866,74666,52826,34346,19226,7466,(-934),(-5974),(-7654),(-6627),(-6770),(-5743),(-4808),(-3781),(-2846),(-1818),(-1962),(-934),0,1680,6720,15120,26880,42000,60480],#[279112,237112,198472,163192,131272,102712,77512,55672,37192,22072,10312,1912,(-3128),(-4808),(-3781),(-2101),(-1818),(-884),144,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280],#[324472,279112,237112,198472,163192,131272,102712,77512,55672,37192,22072,10312,1912,(-3128),(-4808),(-3781),(-2101),(-1818),(-884),144,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,2219,454,2219,1419,840000],#[0,1680,965,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,2219,454,2219,1419,840000],#[0,0,0,0,0,0,0],#[0,(-715),965,251,1931,705,2385],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[2838],#[2124,2839,1159,2384,704,1419,(-261)],#[2124,2839,1159,2384,704,1419,(-261),454,(-715),0,1680,6720,15120],#[2124,2839,1159,2384,704,1419,(-261),454,(-715),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[45804,30684,18924,10524,5484,3804,2124,2839,1159,2384,704,1419,(-261),454,(-715),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[170385,138465,109905,84705,62865,44385,29265,17505,9105,4065,2385,705,1931,251,965,(-715),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[432465,380385,331665,286305,244305,205665,170385,138465,109905,84705,62865,44385,29265,17505,9105,4065,2385,705,1931,251,965,(-715),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,0,2520,0,0,0,0,0,0,0,2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,3360⟩
def g7Rent : Array (Array ℤ) := #[G7R.r23,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1725,0,0,0,0,0,0,4245,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,#[0,0,0,0,854,0,0,0,7780,0,0,0,7501,0,0,0,0,0,0,0,(-202),3315,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,10911,0,0,0,8994,0,0,0,5029,6335,4531,0,0],G7R.r0,G7R.r23]
def g7 : JointOffer := ⟨fun i s => ((g7Rent[(i.val+1)/7-1]?.getD #[])[s.val]?).getD 0,4021⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,(-715),965,0,0,0,0,0,0,0,2137,0,0,0,0,0,0,0,0,0,0,0,0,0,0,182,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4257,0,0,0,0,0,0,0,0,0,19749,24199,20715,0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5595,0,0,0,0,0,0,4257,0,0,0,0,0,0,0,0,0,19749,24199,20715,0,0],G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,26651⟩
def g9Rent : Array (Array ℤ) := #[G7R.r35,G7R.r0,G7R.r35,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,(-573)⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2979),0,0,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g11Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-229),(-498),0,0,0,0,0,0,0,(-498),0,0,(-2644),0,0,0,(-1225),840000,0,(-11),0,0,0,(-509),0,0,0,(-11),(-3075),(-509),0,0,0,0,0,840000,0,0,0],#[0,0,0,0,156,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-604),0,(-1801),0,0],#[0,0,0,3203,4975,0,0,0,5518,0,0,0,4975,0,0,0,0,0,0,0,2440,2538,0,0,0,0,0,1542,7542,0,0,0,0,0,6478,0,4310,0,0,0,2129,0,0,0,0,1246,0,0,0],#[0,0,0,0,654,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,392,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-604),0,(-1303),0,0]]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,1296⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-498),0,0,0,0,0,0,0,(-498),0,0,0,0,0,0,(-2905),0,0,(-11),(-1078),0,0,(-509),0,0,0,(-11),(-4755),(-509),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,1140,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-793),0,0,0,(-1292),0,0,0,0,0,0,0,0],#[0,0,0,86,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-580),0,0,0,0,0,(-1576),0,0,0,0,0,0,0,0,0,0,0,0,(-2669),0,0,0,2158,(-1871),0,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,(-2370)⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,12600⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,13440⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-20836),(-17476),(-20836),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-20836),(-17476),(-20836),0,0],G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,(-14116)⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3589),(-498),0,0,0,0,(-6118),0,0,(-498),0,0,(-6004),0,0,0,(-4585),0,0,(-11),(-6118),0,0,(-509),0,0,0,(-11),(-6435),(-509),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,6491,(-498),0,0,0,0,0,0,0,(-498),0,0,4076,0,0,0,5495,0,0,(-11),0,0,0,(-509),0,0,0,(-11),3645,(-509),0,0,0,0,0,0,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,(-509)⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-1909),(-498),0,0,0,0,0,0,0,(-498),0,0,(-4324),0,0,0,(-2905),0,0,(-11),0,0,0,(-509),0,0,0,(-11),(-4755),(-509),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,840000,3315,0,2816,840000,0,0,3315,0,0,0,2816,0,840000,0,0,0,0,0,840000,0,3303,0,0,0,2805,0,0,840000,3303,0,2805,840000,0,0,0,0,840000,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,2805⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,1664,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,272,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,825,0,2489,0,0],#[0,0,0,0,1664,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2217,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,825,0,2489,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,2489⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,1451,(-498),0,0,0,0,0,0,0,(-498),0,0,(-964),0,0,0,455,0,0,(-11),0,0,0,(-509),0,0,0,(-11),(-1395),(-509),0,0,0,0,0,0,0,0,0],#[0,0,0,885,0,0,0,0,782,0,0,0,1922,0,0,0,0,0,0,0,0,(-731),0,0,0,0,0,797,0,0,0,0,0,0,0,0,(-11),0,0,0,(-509),0,0,0,0,(-450),0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,8730⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,some g7,some g8,some g9,some g10,some g11,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[1229668,1249828,1257073,1284395,1261193,513587,1271431,511938,475039,526459,1267231,878530,1258831,562845,2269104,612249,1250431,888925,1258831,900900,803150,563178,1275631,1521135,1261193,471254,475039,857220,1229668,1076675,1229668,612249,516045,1300831,538944,1535631,1229668,1312546,497807,1031940,1229668,1548849,1229668,663480,934814,498917,1229668,1699425,1271431] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-4578),(-55771),(-2758),0,0,0,(-105014),(-1080331),(-1117939),(-1080829),(-103873),0,(-1678271),(-1080331),(-1188508),(-1209088),(-1188508),(-1080829),(-4245),(-57387),(-1120355),(-1209088),(-1229668),(-1209088),(-1118936),(-55860),(-1459),(-1080342),(-1188508),(-1209088),(-1188508),(-1080840),0,0,(-105806),(-1080342),(-1120785),(-1080840),(-106306),0,0,0,(-4357),(-57106),(-3890),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
def nextRoom : ℤ := 1351
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈RegisteredReverseH4SevenRawPrices1Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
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
  · exact straightPriceReceipt 420 3 proj true (-143) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
theorem sparseTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have t : ∀j:Fin 25,∀b,directTag book j.val b=true:=by decide +kernel
  exact t ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
def paidAndAdmissible (i s:Cell) : Bool := (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈RegisteredReverseH4SevenRawPrices1Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))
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
theorem bothAtPhysicalSeat (i s:Cell) (hs:s∈allowed i) : (decide ((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s) && (decide (s∈RegisteredReverseH4SevenRawPrices1Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s))))=true := by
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
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1First
theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈RegisteredReverseH4SevenRawPrices1Terminal.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed RegisteredReverseH4SevenRawPrices1Terminal.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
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
end RegisteredReverseH4SevenRawPrices1First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFourth
theorem branch1 (q:Equiv.Perm Cell) (hc:q 27=1) (before:∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed j) : ∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices1First.allowed j := by
 have incl : ∀ (i s:Cell),s∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed i → (i=27 ↔ s=1) → s∈GridPrices.RegisteredReverseH4SevenRawPrices1First.allowed i := by decide +kernel
 intro j
 apply incl j (q j) (before j)
 constructor
 · intro e;simpa only [e] using hc
 · intro e;exact q.injective (e.trans hc.symm)
end RegisteredSevenReverseFourth

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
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
  · exact straightPriceReceipt 420 3 proj false (-104) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-421) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices



open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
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
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices1Terminal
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
end RegisteredReverseH4SevenRawPrices1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[3,4,12,20,27],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[3,4,8,12,14,20,21,27,28,34,36,40,44,45,46],[3,4,11,12,21,29,33,36,37,39,40,45],[21,28,36,44],[43],[3,4,20,27,34],[14,21],[20,27,34,44,45,46],[35],[9,10,11,15,19,22,26,29,33,37,38,39],[41],[4,5,20],[4,14,20,27,28,34,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[2],[13],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[7],[42],[1,4,14,20,28,34,44,46],[47],[3,4,8,12,14,20,21,27,28,34,36,40,44,45],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,4,10,4,11,12,13,2,14,15,16,17,18,19,20,4,21,8,22,0,23,0,13,7,24,7,25,0,24,7,26,0,27,0,28,29,30,0,31,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1,2,3],[0,1,2,3,4,5,6],[0,1,3,4,5,6],[3,4,5,6],[6],[0,2,3,4],[2,3],[2,3,4,6],[5],[0,2],[0,2,3,4,5,6],[0],[1],[0,2,4,6],[0,1,2,3,4,5],[0,1,2],[3,4,6],[4,5,6],[2],[0,1,2,4,6]]
def viewRow : Array ℕ := #[0,1,1,2,2,3,2,4,5,6,2,7,2,8,9,10,1,11,1,11,12,13,1,7,2,4,5,14,0,15,0,10,4,4,4,14,0,4,4,15,0,7,0,16,7,4,0,14,2,0,1,1,2,2,6,2,4,17,18,2,15,2,19,14,10,1,14,1,7,20,13,1,7,2,4,17,21,0,7,0,10,4,4,4,7,0,4,4,14,0,14,0,22,11,4,0,14,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,6675,9041,8355,10875,26474],#[0,2917,5437,8355,10875,13792,16312],#[0,0,0,0,0,0,0],#[0,0,0,2917,5437,0,10875],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,6937,5437,0,10875],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r31,#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[33464],#[35984,33464,30546,28026,25109,22589,19671],#[51990,42750,35190,29310,25110,22590,19672,17152,14234,11714,8797,6277,3360],#[142710,123390,105750,89790,75510,62910,51990,42750,35190,29310,25110,22590,19672,17152,14234,11714,8797,6277,3360],#[283035,253635,225915,199875,175515,152835,131835,112515,94875,78915,64635,52035,41115,31875,24315,18435,14235,11715,8797,6277,3360,840,0,840,3360],#[455235,417435,381315,346875,314115,283035,253635,225915,199875,175515,152835,131835,112515,94875,78915,64635,52035,41115,31875,24315,18435,14235,11715,8797,6277,3360,840,0,840,3360,7560],#[717315,669435,623235,578715,535875,494715,455235,417435,381315,346875,314115,283035,253635,225915,199875,175515,152835,131835,112515,94875,78915,64635,52035,41115,31875,24315,18435,14235,11715,8797,6277,3360,840,0,840,3360,7560],#[717315,669435,623235,578715,535875,494715,455235,417435,381315,346875,314115,283035,253635,225915,199875,175515,152835,131835,112515,94875,78915,64635,52035,41115,31875,24315,18435,14235,11715,8797,6277,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040],G7R.r12,G7R.r11,G7R.r10,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-840),(-840),(-1599),921,18254],#[0,(-840),(-840),(-1599),(-1599),(-2439),(-2439)],#[0,0,0,0,0,0,0],#[0,0,0,0,(-759),0,(-1599)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,(-759),0,(-1599)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-840),840000,0,840000,0,840000],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-4878)],#[(-4878),(-4878),(-4038),(-4038),(-3279),(-3279),(-2439)],#[(-678),(-3198),(-4038),(-3198),(-3198),(-2439),(-2439),(-1599),(-1599),(-840),(-840),0,840],#[3522,(-678),(-3198),(-4038),(-3198),(-3198),(-2439),(-2439),(-1599),(-1599),(-840),(-840),0,840,3360,7560,13440,21000,30240],#[65601,51321,38721,27801,18561,11001,5121,921,(-1599),(-2439),(-1599),(-1599),(-840),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000],#[186561,162201,139521,118521,99201,81561,65601,51321,38721,27801,18561,11001,5121,921,(-1599),(-2439),(-1599),(-1599),(-840),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000],#[368001,333561,300801,269721,240321,212601,186561,162201,139521,118521,99201,81561,65601,51321,38721,27801,18561,11001,5121,921,(-1599),(-2439),(-1599),(-1599),(-840),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000],#[441921,404121,368001,333561,300801,269721,240321,212601,186561,162201,139521,118521,99201,81561,65601,51321,38721,27801,18561,11001,5121,921,(-1599),(-2439),(-1599),(-1599),(-840),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[705600,657720,611520,567000,524160,483000,443520,405720,369600,335160,302400,271320,241920,214200,188160,163800,141120,120120,100800,83160,67200,52920,40320,29400,20160,12600,6720,2520,0,(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[1028160,970200,913920,859320,806400,755160,705600,657720,611520,567000,524160,483000,443520,405720,369600,335160,302400,271320,241920,214200,188160,163800,141120,120120,100800,83160,67200,52920,40320,29400,20160,12600,6720,2520,0,(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[1028160,970200,913920,859320,806400,755160,705600,657720,611520,567000,524160,483000,443520,405720,369600,335160,302400,271320,241920,214200,188160,163800,141120,120120,100800,83160,67200,52920,40320,29400,20160,12600,6720,2520,0,(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,1481,(-578),1680,379,41178],#[0,0,0,0,(-1680),(-578),(-723)],#[0,0,0,1102,0,0,0],#[0,0,0,0,0,0,0],#[0,0,1481,(-578),1680,379,41178],#[0,0,0,0,0,0,0],#[0,(-145),957,(-723),379,(-1301),(-199)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-1879)],#[(-3559),(-1879),(-2981),(-1301),(-2403),(-2258),(-1825)],#[1282,180,(-922),(-777),(-1879),(-199),(-1301),379,(-723),(-578),(-145),0,1680],#[15300,6900,1860,180,(-922),(-777),(-1879),(-199),(-1301),379,(-723),(-578),(-145),0,1680,6720,15120,26880,42000],#[107700,82500,60660,42180,27060,15300,6900,1860,180,(-922),(-777),(-1879),(-199),(-1301),379,(-723),(-578),(-145),0,1680,6720,15120,26880,42000,60480],#[283721,241721,203081,167801,135881,107321,82121,60281,41801,26681,14921,6521,1481,(-199),(-1301),379,(-723),957,(-145),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280],#[329081,283721,241721,203081,167801,135881,107321,82121,60281,41801,26681,14921,6521,1481,(-199),(-1301),379,(-723),957,(-145),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,1102,(-578),1102,307,42840],#[0,1680,885,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,1102,(-578),1102,307,42840],#[0,0,0,0,0,0,0],#[0,3757,885,90,1852,3306,1192],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[614],#[1282,614,397,1192,(-488),307,90],#[2294,614,397,1192,(-488),307,90,(-578),1102,0,1680,6720,15120],#[2294,614,397,1192,(-488),307,90,(-578),1102,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[43499,28379,16619,8219,3179,1499,2294,614,397,1192,(-488),307,90,(-578),1102,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[169192,137272,108712,83512,61672,43192,28072,16312,7912,2872,1192,2872,1770,90,885,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[431272,379192,330472,285112,243112,204472,169192,137272,108712,83512,61672,43192,28072,16312,7912,2872,1192,2872,1770,90,885,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,0,2520,0,0,0,0,0,0,0,2963,0,0,0,0,0,0,0,4498,0,0,0,0,0,0,3739,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,3360⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,1761,1680,3441,3360,31559],#[0,0,1680,3441,3360,0,0],#[0,0,840000,0,0,0,0],#[0,0,0,0,0,0,0],#[0,2520,2439,4200,4119,5880,5799],#[0,0,0,0,0,0,0],#[0,0,1761,1680,3441,3360,31559]]
def a7v0Reserve : Array (Array ℤ) := #[#[12600],#[12519,12600,10839,10920,9159,9240,6720],#[49479,31839,19239,11679,9159,9240,7479,7560,5799,5880,3360,3441,1680],#[49479,31839,19239,11679,9159,9240,7479,7560,5799,5880,3360,3441,1680,1761,0,2520,10080,22680,40320],#[49479,31839,19239,11679,9159,9240,7479,7560,5799,5880,3360,3441,1680,1761,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[235679,192839,155039,122279,94080,66360,43680,26040,13440,5880,3360,3441,1680,1761,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[598559,525479,457439,394439,336479,283559,235679,192839,155039,122279,94080,66360,43680,26040,13440,5880,3360,3441,1680,1761,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,1761,(-759),1003,849,30782],#[0,0,0,0,39110,0,(-912)],#[0,0,0,0,0,(-2520),840000],#[0,0,0,0,0,0,0],#[0,(-154),1608,(-912),849,695,90],#[0,0,0,0,0,0,0],#[0,0,1761,(-759),1003,849,30782]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-3343)],#[(-3496),(-3342),(-5103),(-2584),(-4345),(-4191),(-3586)],#[21099,8499,939,(-1581),(-1427),(-3189),(-2584),(-2430),(-4191),(-1671),(-3433),(-3279),(-2674)],#[154352,121592,91659,63939,41259,23619,11019,3459,939,1093,(-669),(-64),90,(-1671),849,(-913),(-759),(-154),0],#[234992,192152,154352,121592,91659,63939,41259,23619,11019,3459,939,1093,(-669),(-64),90,(-1671),849,(-913),(-759),(-154),0,2520,10080,22680,40320],#[597782,524702,456662,393662,335702,282782,234902,192062,154262,121502,91569,63849,41169,23529,10929,3369,849,1003,(-759),1761,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[597782,524702,456662,393662,335702,282782,234902,192062,154262,121502,91569,63849,41169,23529,10929,3369,849,1003,(-759),1761,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,0,2520,0,0,0,(-2917),0,0,0,885,0,4399,0,0,0,0,0,(-99),(-9177),0,0,0,0,0,(-3775),(-8156),0,0,0,0,0,(-3857),0,(-10812),0,0,0,(-9592),0,0,0,(-9159),(-14235),(-5356),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3044,0,0,0,0,0,0,(-3757),0,0,0,0,0,0,0,0,0,(-11697),(-10812),(-7894),0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-975),0,0,0,0,0,0,(-3757),0,0,0,0,0,0,0,0,0,(-11697),(-10812),(-7894),0,0],G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,(-12889)⟩
def g9Rent : Array (Array ℤ) := #[G7R.r27,G7R.r0,G7R.r27,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,2059⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,6792,0,0,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,6720⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,(-1201),(-1581),479,1201,33600],#[0,0,4923,6982,6603,5401,3739],#[0,5004,7741,6982,9421,5401,3739],G7R.r31]
def a11v0Reserve : Array (Array ℤ) := #[#[9140],#[7478,9140,10342,10721,8662,7939,3739],#[154939,108739,70939,41539,20539,7939,3739,5401,9421,6982,7741,4200,0],G7R.r17,G7R.r9]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,(-1201),(-2403),(-1581),307,34440],#[0,0,2710,1508,307,1129,5329],#[0,4326,12745,6910,11092,6530,5329],#[0,(-1201),840000,0,840000,0,840000]]
def a11v1Reserve : Array (Array ℤ) := #[#[4434],#[5257,4435,5636,6837,6016,4128,(-72)],#[109128,71328,41928,20928,8328,4128,5329,6530,5709,6910,2999,(-1201),0],#[506999,418799,338999,267599,204599,149999,103799,65999,36599,15599,2999,(-1201),0,4200,16800,37800,67200,105000,151200],G7R.r9]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,1662,3342,0,0,0,3721,5022,0,5022,4643,0,0,1662,0,0,0,1969,44502,0,5401,5022,0,5022,6323,0,0,0,7081,2041,6323,0,0,0,0,0,42840,0,0,0],#[0,0,0,0,12203,0,0,0,361,7921,0,7542,2565,0,21117,7921,0,0,0,8843,14181,5419,0,0,0,0,0,8382,14000,9601,0,0,0,10523,15861,0,3342,11281,0,10523,2963,0,0,0,17595,6720,20639,0,0],#[0,0,0,0,5483,0,0,0,361,0,0,0,2565,0,14397,0,0,0,0,0,7461,2059,0,0,0,0,0,5022,7280,0,0,0,0,0,9141,0,3342,0,0,0,2963,0,0,0,10875,3360,13919,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,8364⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,0,17640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57960,0,0,0,0,0,0,60480,0,0,0,0,0,0,57960,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,63000⟩
def g15Rent : Array (Array ℤ) := #[G7R.r14,G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,13440⟩
def g16Rent : Array (Array ℤ) := #[G7R.r37,G7R.r37,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,9357⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3739),(-379),0,0,0,0,(-3739),0,(-3739),921,0,0,(-3739),0,0,0,(-3432),0,0,1680,(-3739),0,(-3739),2601,0,0,0,3360,(-3360),2601,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-1761),759,7099,379,443,0,0,759,0,0,0,1680,0,4977,7099,0,0,0,7406,7939,0,2439,0,0,0,3360,0,0,1219,4119,7479,3360,840,0,0,0,0,6277,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,3360⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2059),(-379),0,0,0,0,0,0,0,921,0,0,(-2059),0,0,0,(-1752),0,0,1680,0,0,0,2601,0,0,0,3360,(-1680),2601,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-4281),3279,11299,2899,(-2077),0,0,3279,0,0,0,4200,0,777,11299,0,0,0,11606,3739,0,4959,0,0,0,5880,0,0,(-1301),6639,11679,5880,(-1680),0,0,0,0,2077,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,5880⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r22,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,150803,0,0,0,0,0,138537,0,0,0,0,0,0,140759,142005,0,0,0,0,0,138537,0,0,0,0,0,151200,0,0,0,145754,146160,151200,0,0],#[0,0,0,0,840000,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,840000,0,0,0,0,0,0,0,840000,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,840000,0,840000,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,155400⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-9240),(-7939),(-9619),5564,0,0,(-9240),0,0,0,(-8319),0,0,(-7939),0,0,0,(-7632),0,0,(-7560),0,0,0,(-6639),0,0,6341,(-5880),(-7560),(-6639),5961,0,0,0,0,0,0,0,0],#[0,0,0,0,4200,0,0,0,(-921),0,0,0,1283,0,13115,0,0,0,0,0,6178,777,0,0,0,0,0,3739,5997,0,0,0,0,0,7858,0,2059,0,0,0,1680,0,0,0,9592,2077,0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,some a11v0,some a11v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,none,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[389055,409215,415935,452471,422077,519635,434957,518036,481835,535477,427795,879060,424318,624265,592200,614338,412196,889980,420596,900900,3144337,714326,428156,1519560,422077,478918,481835,659400,389055,1075620,389055,614338,528207,463355,545016,1534680,389055,474275,505798,1031940,389055,1549800,389055,4866337,933660,504515,389055,1701000,434957] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-4011158),0,(-62255),(-8915),(-2329117),0,0,(-112316),(-242096),(-279855),(-242475),(-110112),0,0,(-242096),(-347895),(-368475),(-347895),(-241175),(-6937),(-61478),(-279855),(-368475),(-389055),(-368475),(-279548),(-58515),(-7117),(-240416),(-347895),(-368475),(-347895),(-239495),(-5257),0,(-109335),(-238736),(-279476),(-239494),(-109715),0,0,0,(-3523),(-60177),(-479),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFourth
theorem branch2 (q:Equiv.Perm Cell) (hc:q 27=2) (before:∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed j) : ∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices2Terminal.allowed j := by
 have incl : ∀ (i s:Cell),s∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed i → (i=27 ↔ s=2) → s∈GridPrices.RegisteredReverseH4SevenRawPrices2Terminal.allowed i := by decide +kernel
 intro j
 apply incl j (q j) (before j)
 constructor
 · intro e;simpa only [e] using hc
 · intro e;exact q.injective (e.trans hc.symm)
end RegisteredSevenReverseFourth

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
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
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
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
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices2Terminal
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
end RegisteredReverseH4SevenRawPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,12,20,27],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[2,3,8,12,14,20,21,27,28,34,36,40,44,45,46],[2,3,11,12,21,29,33,36,37,39,40,45],[21,28,36,44],[43],[2,3,20,27,34],[14,21],[20,27,34,44,45,46],[35],[9,10,11,15,19,22,26,29,33,37,38,39],[41],[5,20],[2,14,20,27,28,34,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,8,9,11,12,14,15,19,20,21,27,28,29,33,34,36,37,39,40,44,45,46],[4],[13],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[7],[42],[1,2,14,20,28,34,44,46],[47],[2,3,8,12,14,20,21,27,28,34,36,40,44,45],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,4,10,4,11,12,13,2,14,15,16,17,18,19,20,4,21,8,22,0,23,0,13,7,24,7,25,0,24,7,26,0,27,0,28,29,30,0,31,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1,2,3],[0,1,2,3,4,5,6],[0,1,3,4,5,6],[3,4,5,6],[6],[0,2,3,4],[2,3],[2,3,4,6],[5],[0,2],[0,2,3,4,5,6],[0],[1],[0,2,4,6],[2,3,5,6],[0,1,2,3,4,5],[0,1,2],[2,3,6],[5,6],[4],[0,1,2,4,6],[0,1,2,3,5,6]]
def viewRow : Array ℕ := #[0,1,1,2,2,3,2,4,5,6,2,7,2,8,9,10,1,11,1,11,12,13,1,7,2,4,5,14,0,15,0,10,4,4,4,14,0,4,4,15,0,7,0,16,7,4,0,14,2,0,1,1,2,2,17,2,4,18,19,2,15,2,20,14,10,1,14,1,7,21,13,1,7,2,4,18,22,0,7,0,10,4,4,4,7,0,4,4,14,0,14,0,23,11,24,0,14,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,6930,10214,8457,10977,24494],#[0,3417,5937,9355,11875,14395,16915],#[0,0,0,0,0,0,0],#[0,0,0,2520,5040,0,10977],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,2520,5040,0,10977],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r31,#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[33771],#[36292,33772,30355,27835,25314,22794,19377],#[52194,42954,35394,29514,25314,22794,19377,16857,13440,10920,8400,5880,3360],#[142914,123594,105954,89994,75714,63114,52194,42954,35394,29514,25314,22794,19377,16857,13440,10920,8400,5880,3360],#[283137,253737,226017,199977,175617,152937,131937,112617,94977,79017,64737,52137,41217,31977,24417,18537,14337,11817,8400,5880,3360,840,0,840,3360],#[455337,417537,381417,346977,314217,283137,253737,226017,199977,175617,152937,131937,112617,94977,79017,64737,52137,41217,31977,24417,18537,14337,11817,8400,5880,3360,840,0,840,3360,7560],#[717417,669537,623337,578817,535977,494817,455337,417537,381417,346977,314217,283137,253737,226017,199977,175617,152937,131937,112617,94977,79017,64737,52137,41217,31977,24417,18537,14337,11817,8400,5880,3360,840,0,840,3360,7560],#[717417,669537,623337,578817,535977,494817,455337,417537,381417,346977,314217,283137,253737,226017,199977,175617,152937,131937,112617,94977,79017,64737,52137,41217,31977,24417,18537,14337,11817,8400,5880,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040],G7R.r12,G7R.r11,G7R.r10,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-2367),(-458),(-3589),(-2405),13555],#[0,(-2520),(-2902),(-3742),(-6109),(-8629),(-9011)],#[0,0,0,0,0,0,0],#[0,0,0,(-382),(-1222),0,(-6109)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-382),(-1222),0,(-6109)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-2520),840000,0,840000,0,840000],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-13898)],#[(-16418),(-13898),(-11531),(-11149),(-10309),(-7789),(-5422)],#[(-14738),(-13898),(-11378),(-9011),(-8629),(-7789),(-5269),(-2902),(-2520),(-1680),840,3360,7560],#[(-13898),(-14738),(-13898),(-11378),(-9011),(-8629),(-7789),(-5269),(-2902),(-2520),(-1680),840,3360,7560,13440,21000,30240,41160,53760],#[32531,21611,12371,4811,(-1069),(-5269),(-7789),(-8629),(-7789),(-5269),(-2902),(-2520),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[133331,112331,93011,75371,59411,45131,32531,21611,12371,4811,(-1069),(-5269),(-7789),(-8629),(-7789),(-5269),(-2902),(-2520),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[294611,263531,234131,206411,180371,156011,133331,112331,93011,75371,59411,45131,32531,21611,12371,4811,(-1069),(-5269),(-7789),(-8629),(-7789),(-5269),(-2902),(-2520),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[435731,397931,361811,327371,294611,263531,234131,206411,180371,156011,133331,112331,93011,75371,59411,45131,32531,21611,12371,4811,(-1069),(-5269),(-7789),(-8629),(-7789),(-5269),(-2902),(-2520),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[703920,656040,609840,565320,522480,481320,441840,404040,367920,333480,300720,269640,240240,212520,186480,162120,139440,118440,99120,81480,65520,51240,38640,27720,18480,10920,5040,840,(-1680),(-2520),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[1026480,968520,912240,857640,804720,753480,703920,656040,609840,565320,522480,481320,441840,404040,367920,333480,300720,269640,240240,212520,186480,162120,139440,118440,99120,81480,65520,51240,38640,27720,18480,10920,5040,840,(-1680),(-2520),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[1026480,968520,912240,857640,804720,753480,703920,656040,609840,565320,522480,481320,441840,404040,367920,333480,300720,269640,240240,212520,186480,162120,139440,118440,99120,81480,65520,51240,38640,27720,18480,10920,5040,840,(-1680),(-2520),(-1680),840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,(-1069),(-2176),458,2062,40778],#[0,0,0,0,(-1107),1451,3131],#[0,0,0,2558,0,0,0],#[0,0,0,0,0,0,0],#[0,0,(-1069),(-2176),458,2062,40778],#[0,0,0,0,0,0,0],#[0,2558,4238,3131,2062,955,(-115)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-1222)],#[(-2328),(-1222),(-152),955,(-1603),(-3283),(-2176)],#[3627,1947,(-611),(-2291),(-1221),(-115),955,2062,(-496),(-2176),(-1069),0,1680],#[17067,8667,3627,1947,(-611),(-2291),(-1221),(-115),955,2062,(-496),(-2176),(-1069),0,1680,6720,15120,26880,42000],#[109467,84267,62427,43947,28827,17067,8667,3627,1947,(-611),(-2291),(-1221),(-115),955,2062,(-496),(-2176),(-1069),0,1680,6720,15120,26880,42000,60480],#[283805,241805,203165,167885,135965,107405,82205,60365,41885,26765,15005,6605,1565,(-115),955,2062,3131,4238,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280],#[329165,283805,241805,203165,167885,135965,107405,82205,60365,41885,26765,15005,6605,1565,(-115),955,2062,3131,4238,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,4353,2176,3284,4353,44864],#[0,1107,2787,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,4353,2176,3284,4353,44864],#[0,0,0,0,0,0,0],#[0,6224,2176,3245,4925,9584,6529],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[8704],#[9812,8705,7598,6528,5421,4352,3245],#[9813,8705,7598,6529,5421,4352,3245,2176,1680,0,1680,6720,15120],#[9813,8705,7598,6529,5421,4352,3245,2176,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[52882,37762,26002,17602,12562,10882,9813,8705,7598,6529,5421,4352,3245,2176,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[174529,142609,114049,88849,67009,48529,33409,21649,13249,8209,6529,6605,4925,3245,2176,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[436609,384529,335809,290449,248449,209809,174529,142609,114049,88849,67009,48529,33409,21649,13249,8209,6529,6605,4925,3245,2176,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,4200,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,5651,0,0,0,0,0,0,3895,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,7560⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,764,1527,2291,3055,29171],#[0,0,1527,2291,3055,0,0],#[0,0,840000,0,0,0,0],#[0,0,0,0,0,0,0],#[0,2520,3284,4047,4811,5575,6338],#[0,0,0,0,0,0,0],#[0,0,764,1527,2291,3055,29171]]
def a7v0Reserve : Array (Array ℤ) := #[#[11683],#[12448,11684,10920,10156,9392,8629,6110],#[49713,32073,19473,11913,9393,8629,7865,7102,6338,5574,3055,2291,1527],#[49713,32073,19473,11913,9393,8629,7865,7102,6338,5574,3055,2291,1527,764,0,2520,10080,22680,40320],#[49713,32073,19473,11913,9393,8629,7865,7102,6338,5574,3055,2291,1527,764,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[233291,190451,152651,119891,92171,66055,43375,25735,13135,5575,3055,2291,1527,764,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[596171,523091,455051,392051,334091,281171,233291,190451,152651,119891,92171,66055,43375,25735,13135,5575,3055,2291,1527,764,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,(-611),(-1222),(-1833),(-2405),26155],#[0,0,0,26613,0,0,(-6224)],#[0,0,0,0,0,0,840000],#[0,0,0,0,0,0,0],#[0,(-611),(-1222),(-1833),1527,(-4964),(-7445)],#[0,0,0,0,0,0,0],#[0,0,(-611),(-1222),(-1833),(-2405),26155]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-8668)],#[(-11188),(-8668),(-8057),(-7446),(-6835),(-6224),(-3704)],#[(-7330),(-9850),(-9278),(-8667),(-8056),(-7445),(-4964),(-2444),(-1833),(-1222),(-611),0,2520],#[80870,53150,30470,12830,230,(-7330),(-9850),(-9278),(-8667),(-8056),(-7445),(-4964),(-2444),(-1833),(-1222),(-611),0,2520,10080],#[222830,179990,142190,109430,80870,53150,30470,12830,230,(-7330),(-9850),(-9278),(-8667),(-8056),(-7445),(-4964),(-2444),(-1833),(-1222),(-611),0,2520,10080,22680,40320],#[593155,520075,452035,389035,331075,278155,230275,187435,149635,116875,88315,60595,37915,20275,7675,115,(-2405),(-1833),(-1222),(-611),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[593155,520075,452035,389035,331075,278155,230275,187435,149635,116875,88315,60595,37915,20275,7675,115,(-2405),(-1833),(-1222),(-611),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,5040,0,0,0,0,897,0,0,0,9030,0,4066,0,0,0,0,0,5823,(-8553),0,0,0,0,0,649,(-8858),0,0,0,0,0,1413,0,(-8553),0,0,0,(-3513),0,0,0,(-10691),(-11913),(-1985),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1680),0,0,0,0,0,0,(-3513),0,0,0,0,0,0,0,0,0,(-19263),(-14223),(-12543),0,0],G7R.r0,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2444,0,0,0,0,0,0,(-3513),0,0,0,0,0,0,0,0,0,(-19263),(-14223),(-12543),0,0],G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,(-14376)⟩
def g9Rent : Array (Array ℤ) := #[G7R.r28,G7R.r0,G7R.r28,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,5384⟩
def g10Rent : Array (Array ℤ) := #[G7R.r21,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,6720⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,(-764),(-191),764,3016,33333],#[0,0,6453,7407,7980,7216,5002],#[0,7751,9164,7407,10691,7216,5002],G7R.r31]
def a11v0Reserve : Array (Array ℤ) := #[#[12218],#[10004,12218,12982,12409,11455,9202,5002],#[156202,110002,72202,42802,21802,9202,5002,7216,10691,7407,9164,4200,0],G7R.r17,G7R.r9]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,(-1451),(-2902),(-2673),(-1756),30355],#[0,0,1145,8324,(-1756),(-458),3742],#[0,4200,7255,6415,13975,5193,3742],#[0,(-1451),840000,0,840000,0,840000]]
def a11v1Reserve : Array (Array ℤ) := #[#[534],#[1833,535,1986,3436,3208,2291,(-1909)],#[107291,69491,40091,19091,6491,2291,3742,5193,4964,5804,2749,(-1451),0],#[506749,418549,338749,267349,204349,149749,103549,65749,36349,15349,2749,(-1451),0,4200,16800,37800,67200,105000,151200],G7R.r9]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,153,1260,0,0,0,3665,3513,0,3513,1260,0,0,1909,0,0,0,153,40664,0,5193,3513,0,3513,2787,0,0,0,5345,2215,4124,0,0,0,0,0,40931,0,0,0],#[0,0,0,6109,0,0,0,0,1565,7789,0,6720,3589,0,19855,9125,0,0,0,6720,12600,5613,0,0,0,0,0,5804,12867,10653,0,0,0,8247,14127,0,3093,10805,0,9584,2024,0,0,0,13173,6071,18671,0,0],#[0,0,0,2749,0,0,0,0,1565,0,0,0,3589,0,13135,0,0,0,0,0,5880,2253,0,0,0,0,0,2444,6147,0,0,0,0,0,7407,0,3093,0,0,0,2024,0,0,0,6453,2711,11951,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,5536⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,12600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40320,0,0,0,0,0,0,42840,0,0,0,0,0,0,40320,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,45360⟩
def g15Rent : Array (Array ℤ) := #[G7R.r14,G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,13440⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7484,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2749,6109,2749,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2749,6109,2749,0,0],G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,9469⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3856),(-1069),0,0,0,1336,(-3856),0,(-3856),(-1069),0,0,(-2100),0,0,0,(-3856),0,0,2864,(-3856),0,(-3856),458,0,0,0,3016,(-1795),1795,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1947,3131,9355,2062,3971,0,0,4467,0,0,0,2062,0,7675,11111,0,0,0,9355,7865,0,5995,0,0,0,3589,0,0,3475,6147,11416,4925,2405,0,0,0,0,8133,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,4925⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2176),(-1069),0,0,0,1336,0,0,0,(-1069),0,0,(-420),0,0,0,(-2176),0,0,2864,0,0,0,458,0,0,0,3016,(-115),1795,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-573),5651,13555,4582,1451,0,0,6987,0,0,0,4582,0,3475,15311,0,0,0,13555,3665,0,8515,0,0,0,6109,0,0,955,8667,15616,7445,(-115),0,0,0,0,3933,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,7445⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r38,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,182776,0,0,0,0,0,171780,0,0,0,0,0,0,174109,174262,0,0,0,0,0,171780,0,0,0,0,0,184800,0,0,0,176400,172200,184800,0,0],#[0,0,840000,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,840000,0,0,0,0,0,0,0,840000,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,840000,0,840000,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,189000⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-9240),(-8056),(-10309),6720,0,0,(-7904),0,0,0,(-10309),0,0,(-6300),0,0,0,(-8056),0,0,(-6376),0,0,0,(-8782),0,0,6224,(-6224),(-5995),(-7445),5155,0,0,0,0,0,0,0,0],#[0,0,0,2520,0,0,0,0,1336,0,0,0,3360,0,12905,0,0,0,0,0,5651,2024,0,0,0,0,0,2215,5918,0,0,0,0,0,7178,0,2864,0,0,0,1795,0,0,0,6224,2482,0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,1794⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,some a11v0,some a11v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,none,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[388042,408202,414922,450260,423819,521106,431494,518205,481626,535920,426415,879060,421795,601479,592200,610146,411066,889980,419466,900900,3144655,747830,427026,1519560,423819,477655,481626,659400,388042,1075620,388042,610146,528361,464597,547261,1534680,388042,475517,504535,1031940,388042,1549800,388042,4866655,933660,504306,388042,1701000,431494] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-4013406),(-12906),(-59526),0,(-2342035),0,0,(-109850),(-240966),(-278842),(-242035),(-107826),0,0,(-239630),(-346882),(-367462),(-346882),(-242035),(-7255),(-60022),(-277086),(-367462),(-388042),(-367462),(-278842),(-59831),(-6987),(-238102),(-346882),(-367462),(-346882),(-240507),(-5728),0,(-108322),(-237950),(-276780),(-239171),(-109391),0,0,0,(-6682),(-59564),(-1184),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFourth
theorem branch4 (q:Equiv.Perm Cell) (hc:q 27=4) (before:∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed j) : ∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices4Terminal.allowed j := by
 have incl : ∀ (i s:Cell),s∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed i → (i=27 ↔ s=4) → s∈GridPrices.RegisteredReverseH4SevenRawPrices4Terminal.allowed i := by decide +kernel
 intro j
 apply incl j (q j) (before j)
 constructor
 · intro e;simpa only [e] using hc
 · intro e;exact q.injective (e.trans hc.symm)
end RegisteredSevenReverseFourth

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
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
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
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
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices4Terminal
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
end RegisteredReverseH4SevenRawPrices4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,4,12,27],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[2,3,4,8,12,14,21,27,28,34,36,40,44,45,46],[2,3,4,11,12,21,29,33,36,37,39,40,45],[21,28,36,44],[43],[2,3,4,27,34],[14,21],[27,34,44,45,46],[35],[9,10,11,15,19,22,26,29,33,37,38,39],[41],[4,5],[2,4,14,27,28,34,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,14,15,19,21,27,28,29,33,34,36,37,39,40,44,45,46],[20],[13],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[7],[42],[1,2,4,14,28,34,44,46],[47],[2,3,4,8,12,14,21,27,28,34,36,40,44,45],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,4,10,4,11,12,13,2,14,15,16,17,18,19,20,4,21,8,22,0,23,0,13,7,24,7,25,0,24,7,26,0,27,0,28,29,30,0,31,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1,3],[0,1,2,3,4,5,6],[0,1,3,4,5,6],[3,4,5,6],[6],[0,3,4],[2,3],[3,4,6],[5],[0],[0,2,3,4,5,6],[2],[1],[0,2,4,6],[2,3,4,5,6],[0,1,2,3,4,5],[0,1,2],[2,3,4,6],[4,5],[0,1,2,4,6]]
def viewRow : Array ℕ := #[0,1,1,2,2,3,2,4,5,6,2,7,2,8,9,10,1,11,1,11,12,13,1,7,2,4,5,14,0,15,0,10,4,4,4,12,0,4,4,15,0,7,0,16,7,4,0,12,2,0,1,1,2,2,17,2,4,18,19,2,15,2,20,12,20,1,12,1,7,21,13,1,7,2,4,18,7,0,7,0,20,4,4,4,7,0,4,4,12,0,12,0,22,11,4,0,12,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => (-168)*((u:ℤ)-3),fun k u => 0+168*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,4488,3360,4200,6720,23328],#[0,2520,3360,5880,6720,7560,10080],#[0,0,0,0,0,0,0],#[0,0,0,0,840,0,4200],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,840,0,4200],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r31,#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[12600],#[13440,12600,10080,9240,8400,5880,5040],#[21840,15960,11760,9240,8400,5880,5040,2520,1680,840,0,840,3360],#[92400,76440,62160,49560,38640,29400,21840,15960,11760,9240,8400,5880,5040,2520,1680,840,0,840,3360],#[219240,193200,168840,146160,125160,105840,88200,72240,57960,45360,34440,25200,17640,11760,7560,5040,4200,1680,840,0,840,3360,7560,13440,21000],#[374640,340200,307440,276360,246960,219240,193200,168840,146160,125160,105840,88200,72240,57960,45360,34440,25200,17640,11760,7560,5040,4200,1680,840,0,840,3360,7560,13440,21000,30240],#[616560,572040,529200,488040,448560,410760,374640,340200,307440,276360,246960,219240,193200,168840,146160,125160,105840,88200,72240,57960,45360,34440,25200,17640,11760,7560,5040,4200,1680,840,0,840,3360,7560,13440,21000,30240],#[710640,662760,616560,572040,529200,488040,448560,410760,374640,340200,307440,276360,246960,219240,193200,168840,146160,125160,105840,88200,72240,57960,45360,34440,25200,17640,11760,7560,5040,4200,1680,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000],G7R.r12,G7R.r11,G7R.r10,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-3144),(-2400),(-5544),(-3648),15504],#[0,(-3144),(-5040),(-8808),(-13008),(-16152),(-18672)],#[0,0,0,0,0,0,0],#[0,0,0,(-936),(-5664),0,(-13008)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-936),(-5664),0,(-13008)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-4200),840000,0,840000,0,840000],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-22656)],#[(-26856),(-22656),(-19512),(-16992),(-13848),(-9648),(-6504)],#[(-26856),(-22656),(-19512),(-16368),(-13848),(-9648),(-6504),(-3360),(-840),3360,7560,13440,21000],#[(-29376),(-26856),(-22656),(-19512),(-16368),(-13848),(-9648),(-6504),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000],#[3792,(-3768),(-9648),(-13848),(-16368),(-17208),(-16368),(-13848),(-9648),(-6504),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[84432,66792,50832,36552,23952,13032,3792,(-3768),(-9648),(-13848),(-16368),(-17208),(-16368),(-13848),(-9648),(-6504),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[225552,197832,171792,147432,124752,103752,84432,66792,50832,36552,23952,13032,3792,(-3768),(-9648),(-13848),(-16368),(-17208),(-16368),(-13848),(-9648),(-6504),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[427152,389352,353232,318792,286032,254952,225552,197832,171792,147432,124752,103752,84432,66792,50832,36552,23952,13032,3792,(-3768),(-9648),(-13848),(-16368),(-17208),(-16368),(-13848),(-9648),(-6504),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[702240,654360,608160,563640,520800,479640,440160,402360,366240,331800,299040,267960,238560,210840,184800,160440,137760,116760,97440,79800,63840,49560,36960,26040,16800,9240,3360,(-840),(-3360),(-4200),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[1024800,966840,910560,855960,803040,751800,702240,654360,608160,563640,520800,479640,440160,402360,366240,331800,299040,267960,238560,210840,184800,160440,137760,116760,97440,79800,63840,49560,36960,26040,16800,9240,3360,(-840),(-3360),(-4200),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[1024800,966840,910560,855960,803040,751800,702240,654360,608160,563640,520800,479640,440160,402360,366240,331800,299040,267960,238560,210840,184800,160440,137760,116760,97440,79800,63840,49560,36960,26040,16800,9240,3360,(-840),(-3360),(-4200),(-3360),(-840),3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,(-1680),(-3360),(-2088),(-288),41808],#[0,0,0,0,(-1680),(-3360),144],#[0,0,0,(-1680),0,0,0],#[0,0,0,0,0,0,0],#[0,0,(-1680),(-3360),(-2088),(-288),41808],#[0,0,0,0,0,0,0],#[0,(-1680),8400,(-5040),(-6720),(-8400),(-10080)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-11760)],#[(-13440),(-11760),(-10080),(-8400),(-6720),(-5040),(-3360)],#[(-12168),(-13848),(-15120),(-13440),(-11760),(-10080),(-8400),(-6720),(-5040),(-3360),(-1680),0,1680],#[4752,(-3648),(-8688),(-10488),(-12168),(-13440),(-11760),(-10080),(-8400),(-6720),(-5040),(-3360),(-1680),0,1680,6720,15120,26880,42000],#[97152,71952,50112,31632,16512,4752,(-3648),(-8688),(-10488),(-12168),(-13440),(-11760),(-10080),(-8400),(-6720),(-5040),(-3360),(-1680),0,1680,6720,15120,26880,42000,60480],#[273840,231840,193200,157920,126000,97440,72240,50400,31920,16800,5040,(-3360),(-8400),(-10080),(-8400),(-6720),(-5040),(-3360),(-1680),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280],#[319200,273840,231840,193200,157920,126000,97440,72240,50400,31920,16800,5040,(-3360),(-8400),(-10080),(-8400),(-6720),(-5040),(-3360),(-1680),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,(-1464),(-6048),(-3864),(-2688),37056],#[0,1680,3360,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,(-1464),(-6048),(-3864),(-2688),37056],#[0,0,0,0,0,0,0],#[0,3984,3360,5040,6720,5880,672],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-5376)],#[(-3696),(-5376),(-3696),672,(-1008),(-2688),(-4368)],#[(-3696),(-5376),(-3696),672,(-1008),(-2688),(-4368),(-6048),(-4368),0,1680,6720,15120],#[(-3696),(-5376),(-3696),672,(-1008),(-2688),(-4368),(-6048),(-4368),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[39984,24864,13104,4704,(-336),(-2016),(-3696),(-5376),(-3696),672,(-1008),(-2688),(-4368),(-6048),(-4368),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[168672,136752,108192,82992,61152,42672,27552,15792,7392,2352,672,2352,6720,5040,3360,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[430752,378672,329952,284592,242592,203952,168672,136752,108192,82992,61152,42672,27552,15792,7392,2352,672,2352,6720,5040,3360,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,9072,6720,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,7560⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,2520,2520,2232,2232,31440],#[0,0,0,34392,50160,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,16368,20160,22680,22680,22680,22392],#[0,0,0,0,0,0,0],#[0,0,2520,2520,2232,2232,31440]]
def a7v0Reserve : Array (Array ℤ) := #[#[27144],#[34704,27144,24624,24624,24912,24912,12312],#[34704,27144,24624,24624,24912,24912,12312,4752,2232,2232,2520,2520,0],#[34704,27144,24624,24624,24912,24912,12312,4752,2232,2232,2520,2520,0,2520,10080,22680,40320,63000,90720],#[64944,47304,34704,27144,24624,24624,24912,24912,12312,4752,2232,2232,2520,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[235560,192720,154920,122160,92952,65232,42552,24912,12312,4752,2232,2232,2520,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[598440,525360,457320,394320,336360,283440,235560,192720,154920,122160,92952,65232,42552,24912,12312,4752,2232,2232,2520,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,(-624),(-2400),(-3024),(-3648),24456],#[0,0,0,(-624),(-1248),0,(-3648)],#[0,0,0,0,0,(-1776),0],#[0,0,0,0,0,0,0],#[0,(-624),(-1248),(-3024),(-384),(-5424),(-6048)],#[0,0,0,0,0,0,0],#[0,0,(-624),(-2400),(-3024),(-3648),24456]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-7824)],#[(-9600),(-7824),(-7200),(-5424),(-4800),(-4176),(-2400)],#[(-10848),(-10224),(-9600),(-7824),(-7200),(-5424),(-4800),(-4176),(-2400),(-1776),0,2520,10080],#[30624,12984,384,(-7176),(-9696),(-9072),(-8448),(-7824),(-6048),(-5424),(-3648),(-3024),(-2400),(-624),0,2520,10080,22680,40320],#[222528,179688,141888,109128,81024,53304,30624,12984,384,(-7176),(-9696),(-9072),(-8448),(-7824),(-6048),(-5424),(-3648),(-3024),(-2400),(-624),0,2520,10080,22680,40320],#[591456,518376,450336,387336,329376,276456,228576,185736,147936,115176,87072,59352,36672,19032,6432,(-1128),(-3648),(-3024),(-2400),(-624),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[591456,518376,450336,387336,329376,276456,228576,185736,147936,115176,87072,59352,36672,19032,6432,(-1128),(-3648),(-3024),(-2400),(-624),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,5040,6720,0,0,0,(-3168),0,0,0,7176,0,8400,0,0,0,0,0,0,(-7560),0,0,0,0,0,5736,(-7560),0,0,0,0,0,13104,0,(-8616),0,0,0,1488,0,0,0,(-7416),(-6264),4776,0,0],G7R.r32,G7R.r0,G7R.r32,G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,(-6912)⟩
def g9Rent : Array (Array ℤ) := #[G7R.r24,G7R.r0,G7R.r24,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,2592⟩
def g10Rent : Array (Array ℤ) := #[G7R.r21,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,6720⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,(-624),(-624),(-1032),(-288),33408],#[0,0,4944,32520,4536,3912,3288],#[0,4560,24360,4536,11760,3912,3288],G7R.r31]
def a11v0Reserve : Array (Array ℤ) := #[#[7200],#[6576,7200,7824,7824,8232,7488,3288],#[154488,108288,70488,41088,20088,7488,3288,3912,8112,4536,8736,4200,0],G7R.r17,G7R.r9]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,(-408),(-3312),(-2808),(-2688),28656],#[0,0,624,216,(-2688),(-2184),2016],#[0,4416,7272,4824,6984,2424,2016],#[0,(-2904),840000,0,840000,0,840000]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-3576)],#[(-3072),(-3576),(-3168),(-264),(-768),(-888),(-5088)],#[104112,66312,36912,15912,3312,(-888),(-480),2424,1920,4368,1296,(-2904),0],#[505296,417096,337296,265896,202896,148296,102096,64296,34896,13896,1296,(-2904),0,4200,16800,37800,67200,105000,151200],G7R.r9]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3648),(-1464),0,0,0,1560,(-120),0,(-120),(-1968),0,0,(-960),0,0,0,(-3648),36096,0,1272,(-120),0,(-120),(-2376),0,0,0,648,(-3648),(-1752),0,0,0,0,0,38160,0,0,0],#[0,0,0,3456,5976,0,0,0,(-1608),5328,0,2928,(-4272),0,24024,5952,0,0,0,2424,0,5544,0,0,0,0,0,168,11424,5664,0,0,0,2016,13416,0,(-2016),5040,0,2640,(-4920),0,0,0,9888,2232,14112,0,0],#[0,0,0,(-240),(-912),0,0,0,(-2280),0,0,0,(-4272),0,16464,0,0,0,0,0,0,1344,0,0,0,0,0,(-3024),3864,0,0,0,0,0,6864,0,(-2688),0,0,0,(-4920),0,0,0,2664,(-1464),7224,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,(-5040)⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,6936,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-27720),0,0,0,0,0,0,(-40320),0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g15Rent : Array (Array ℤ) := #[G7R.r14,G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,13440⟩
def g16Rent : Array (Array ℤ) := #[G7R.r30,G7R.r30,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,(-3288)⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-6264),(-2400),0,0,0,624,(-6096),0,(-6096),(-2904),0,0,(-3576),0,0,0,(-6264),0,0,336,(-6096),0,(-6096),(-3312),0,0,0,(-288),(-6264),(-2688),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1248,3144,6960,744,(-1416),0,0,3768,0,0,0,240,0,10080,9648,0,0,0,6960,4704,0,3480,0,0,0,(-168),0,0,840,2856,6960,456,(-2064),0,0,0,0,6768,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,456⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-4584),(-2400),0,0,0,624,0,0,0,(-2904),0,0,(-1896),0,0,0,(-4584),0,0,336,0,0,0,(-3312),0,0,0,(-288),(-4584),(-2688),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-1272),5664,11160,3264,(-3936),0,0,6288,0,0,0,2760,0,5880,13848,0,0,0,11160,504,0,6000,0,0,0,2352,0,0,(-1680),5376,11160,2976,(-4584),0,0,0,0,2568,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,2976⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,179952,0,0,0,0,0,0,0,0,0,190368,0,0,0,0,0,0,0,0,0,0,0,0,147000,178176,0,0,0,0,0,178152,0,0,0,0,0,184800,0,0,0,177264,180096,184800,0,0],#[0,0,840000,0,840000,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,840000,0,840000,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,189000⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-9240),(-10464),(-11640),1320,0,0,(-8616),0,0,0,(-12144),0,0,(-7776),0,0,0,(-10464),0,0,(-8904),0,0,0,(-12552),0,0,3576,(-9528),(-10464),(-11928),672,0,0,0,0,0,0,0,0],#[0,0,0,2328,1488,0,0,0,624,0,0,0,(-2040),0,19536,0,0,0,0,0,0,4416,0,0,0,0,0,(-960),6936,0,0,0,0,0,8928,0,216,0,0,0,(-2688),0,0,0,5400,1104,0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,(-2688)⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,some a11v0,some a11v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,none,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[396912,417072,423960,455160,424632,532800,440592,519960,488448,540960,434088,879396,427032,575400,592704,604728,417696,890484,426096,900900,815628,753912,433656,1519056,424632,481824,488448,659400,396912,1075116,396912,604728,533064,471240,561960,1534176,396912,482160,508368,1031940,396912,1550304,396912,4873536,933324,510936,396912,1701504,440592] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-4023420),(-16800),(-66348),(-18048),0,0,0,(-117192),(-247596),(-287880),(-249996),(-119856),0,0,(-246972),(-355752),(-376332),(-355752),(-250500),0,(-64260),(-285192),(-376332),(-396912),(-376332),(-287880),(-69636),(-12600),(-247260),(-355752),(-376332),(-355752),(-250908),(-10608),0,(-117600),(-247884),(-287880),(-250284),(-120504),0,0,0,(-14136),(-67572),(-9912),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFourth
theorem branch20 (q:Equiv.Perm Cell) (hc:q 27=20) (before:∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed j) : ∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices20Terminal.allowed j := by
 have incl : ∀ (i s:Cell),s∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed i → (i=27 ↔ s=20) → s∈GridPrices.RegisteredReverseH4SevenRawPrices20Terminal.allowed i := by decide +kernel
 intro j
 apply incl j (q j) (before j)
 constructor
 · intro e;simpa only [e] using hc
 · intro e;exact q.injective (e.trans hc.symm)
end RegisteredSevenReverseFourth

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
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
  · exact straightPriceReceipt 420 3 proj true 168 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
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
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices20Terminal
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
end RegisteredReverseH4SevenRawPrices20Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[10,16,18,22,26,30,32,38],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[8,9,10,11,15,19,22,26,27,29,33,36,37,38,39,40,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[2,3,4,12,20,27],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[2,3,4,8,12,14,20,21,27,28,36,40,44,45,46],[2,3,4,11,12,21,29,33,36,37,39,40,45],[21,28,36,44],[43],[2,3,4,20,27],[14,21],[20,27,44,45,46],[35],[9,10,11,15,19,22,26,29,33,37,38,39],[41],[4,5,20],[2,4,14,20,27,28,40,44,45,46],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,14,15,19,20,21,27,28,29,33,36,37,39,40,44,45,46],[34],[13],[3,8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,38,39,40,45],[6],[7],[42],[1,2,4,14,20,28,44,46],[47],[2,3,4,8,12,14,20,21,27,28,36,40,44,45],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,4,10,4,11,12,13,2,14,15,16,17,18,19,20,4,21,8,22,0,23,0,13,7,24,7,25,0,24,7,26,0,27,0,28,29,30,0,31,6]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1,2,3],[0,1,2,3,4,5,6],[0,1,3,4,5,6],[3,4,5,6],[6],[0,2,3],[2,3],[2,3,6],[5],[0,2],[0,2,3,4,5,6],[4],[1],[0],[0,2,4,6],[2,3,4,5,6],[0,1,2,3,4,5],[0,1,2],[2,3,4,6],[4,5,6],[0,1,2,4,6]]
def viewRow : Array ℕ := #[0,1,1,2,2,3,2,4,5,6,2,7,2,8,9,10,1,11,1,11,12,13,1,7,2,4,5,14,0,15,0,10,4,4,4,16,0,4,4,15,0,7,0,17,7,4,0,16,2,0,1,1,2,2,18,2,4,19,20,2,15,2,21,16,21,1,16,1,7,22,13,1,7,2,4,19,7,0,7,0,21,4,4,4,7,0,4,4,16,0,16,0,23,11,4,0,16,2]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => (-232)*((u:ℤ)-3),fun k u => 0+232*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => (-379)*((u:ℤ)-3),fun k u => 0+379*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,(-357),483,(-357),483,15384],#[0,(-357),483,(-357),483,125,965],#[0,0,0,0,0,0,0],#[0,0,0,840,0,0,483],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,840,0,0,483],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r31,#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[608],#[1448,608,966,126,965,125,483],#[4326,1806,966,1806,2163,1323,483,1323,1680,840,0,840,3360],#[54726,42126,31206,21966,14406,8526,4326,1806,966,1806,2163,1323,483,1323,1680,840,0,840,3360],#[165123,142443,121443,102123,84483,68523,54243,41643,30723,21483,13923,8043,3843,1323,483,1323,1680,840,0,840,3360,7560,13440,21000,30240],#[303723,272643,243243,215523,189483,165123,142443,121443,102123,84483,68523,54243,41643,30723,21483,13923,8043,3843,1323,483,1323,1680,840,0,840,3360,7560,13440,21000,30240,41160],#[525483,484323,444843,407043,370923,336483,303723,272643,243243,215523,189483,165123,142443,121443,102123,84483,68523,54243,41643,30723,21483,13923,8043,3843,1323,483,1323,1680,840,0,840,3360,7560,13440,21000,30240,41160],#[706923,659043,612843,568323,525483,484323,444843,407043,370923,336483,303723,272643,243243,215523,189483,165123,142443,121443,102123,84483,68523,54243,41643,30723,21483,13923,8043,3843,1323,483,1323,1680,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040],G7R.r12,G7R.r11,G7R.r10,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-2331),(-1614),(-5937),(-5685),8701],#[0,(-4944),(-9144),(-11664),(-15864),(-20808),(-25008)],#[0,0,0,0,0,0,0],#[0,0,0,(-2520),(-6720),0,(-15864)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-2520),(-6720),0,(-15864)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-4944),840000,0,840000,0,840000],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-29112)],#[(-34056),(-29112),(-26592),(-22392),(-18192),(-13248),(-10728)],#[(-33312),(-29112),(-24168),(-19968),(-17448),(-13248),(-8304),(-4104),(-1584),2616,7560,13440,21000],#[(-35832),(-33312),(-29112),(-24168),(-19968),(-17448),(-13248),(-8304),(-4104),(-1584),2616,7560,13440,21000,30240,41160,53760,68040,84000],#[192,(-7368),(-13248),(-17448),(-19968),(-20808),(-19968),(-17448),(-13248),(-8304),(-4104),(-1584),2616,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[80832,63192,47232,32952,20352,9432,192,(-7368),(-13248),(-17448),(-19968),(-20808),(-19968),(-17448),(-13248),(-8304),(-4104),(-1584),2616,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[221952,194232,168192,143832,121152,100152,80832,63192,47232,32952,20352,9432,192,(-7368),(-13248),(-17448),(-19968),(-20808),(-19968),(-17448),(-13248),(-8304),(-4104),(-1584),2616,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[423552,385752,349632,315192,282432,251352,221952,194232,168192,143832,121152,100152,80832,63192,47232,32952,20352,9432,192,(-7368),(-13248),(-17448),(-19968),(-20808),(-19968),(-17448),(-13248),(-8304),(-4104),(-1584),2616,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[701496,653616,607416,562896,520056,478896,439416,401616,365496,331056,298296,267216,237816,210096,184056,159696,137016,116016,96696,79056,63096,48816,36216,25296,16056,8496,2616,(-1584),(-4104),(-4944),(-4104),(-1584),2616,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[1024056,966096,909816,855216,802296,751056,701496,653616,607416,562896,520056,478896,439416,401616,365496,331056,298296,267216,237816,210096,184056,159696,137016,116016,96696,79056,63096,48816,36216,25296,16056,8496,2616,(-1584),(-4104),(-4944),(-4104),(-1584),2616,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[1024056,966096,909816,855216,802296,751056,701496,653616,607416,562896,520056,478896,439416,401616,365496,331056,298296,267216,237816,210096,184056,159696,137016,116016,96696,79056,63096,48816,36216,25296,16056,8496,2616,(-1584),(-4104),(-4944),(-4104),(-1584),2616,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,(-773),(-1546),(-821),(-950),39151],#[0,0,0,0,(-773),(-902),(-177)],#[0,0,0,724,0,0,0],#[0,0,0,0,0,0,0],#[0,0,(-773),(-1546),(-821),(-950),39151],#[0,0,0,0,0,0,0],#[0,724,596,(-177),(-950),(-1723),(-2496)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-3270)],#[(-4042),(-3269),(-2496),(-1724),(-2448),(-2319),(-1546)],#[(-2722),(-3446),(-3318),(-4042),(-3269),(-2496),(-1723),(-950),(-822),(-1546),(-773),0,1680],#[11674,3274,(-1766),(-3446),(-3317),(-4042),(-3269),(-2496),(-1723),(-950),(-822),(-1546),(-773),0,1680,6720,15120,26880,42000],#[104074,78874,57034,38554,23434,11674,3274,(-1766),(-3446),(-3317),(-4042),(-3269),(-2496),(-1723),(-950),(-822),(-1546),(-773),0,1680,6720,15120,26880,42000,60480],#[281424,239424,200784,165504,133584,105024,79824,57984,39504,24384,12624,4224,(-816),(-2496),(-1723),(-950),(-177),596,724,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280],#[326784,281424,239424,200784,165504,133584,105024,79824,57984,39504,24384,12624,4224,(-816),(-2496),(-1723),(-950),(-177),596,724,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],G7R.r7,G7R.r5,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,(-447),(-4404),(-3734),(-4404),31706],#[0,(-670),0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,(-447),(-4404),(-3734),(-4404),31706],#[0,0,0,0,0,0,0],#[0,670,0,2054,0,2987,(-4404)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-8808)],#[(-9478),(-8808),(-7128),(-4404),(-5074),(-4404),(-5074)],#[(-8138),(-8808),(-7128),(-4404),(-3734),(-4404),(-3734),(-4404),(-2724),0,1680,6720,15120],#[(-8138),(-8808),(-7128),(-4404),(-3734),(-4404),(-3734),(-4404),(-2724),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[33192,18072,6312,(-2088),(-7128),(-8808),(-8138),(-8808),(-7128),(-4404),(-3734),(-4404),(-3734),(-4404),(-2724),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[163596,131676,103116,77916,56076,37596,22476,10716,2316,(-2724),(-4404),(-2724),0,1680,0,670,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[425676,373596,324876,279516,237516,198876,163596,131676,103116,77916,56076,37596,22476,10716,2316,(-2724),(-4404),(-2724),0,1680,0,670,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],G7R.r8,G7R.r6,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,7900,6720,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,3658,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,7560⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,0,(-515),0,(-515),(-903),26599],#[0,0,38643,1744,0,0,0],#[0,0,840000,0,0,0,0],#[0,0,0,0,0,0,0],#[0,2520,2132,1744,2132,4065,1229],#[0,0,0,0,0,0,0],#[0,0,(-515),0,(-515),(-903),26599]]
def a7v0Reserve : Array (Array ℤ) := #[#[714],#[326,714,1229,714,1229,1617,(-903)],#[326,714,1229,714,1229,1617,(-903),(-515),0,(-515),0,2520,10080],#[326,714,1229,714,1229,1617,(-903),(-515),0,(-515),0,2520,10080,22680,40320,63000,90720,123480,161280],#[40646,23006,10406,2846,326,714,1229,714,1229,1617,(-903),(-515),0,(-515),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[230719,187879,150079,117319,89599,62097,39417,21777,9177,1617,(-903),(-515),0,(-515),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],#[593599,520519,452479,389479,331519,278599,230719,187879,150079,117319,89599,62097,39417,21777,9177,1617,(-903),(-515),0,(-515),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,0,(-1103),(-2906),(-4709),(-5685),19106],#[0,0,0,(-1103),(-2906),0,(-5811)],#[0,0,0,0,0,(-1803),840000],#[0,0,0,0,0,0,0],#[0,(-1803),(-3606),(-4709),(-6511),(-8314),(-9417)],#[0,0,0,0,0,0,0],#[0,0,(-1103),(-2906),(-4709),(-5685),19106]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-11221)],#[(-13024),(-11221),(-10118),(-8315),(-6512),(-5409),(-3606)],#[(-15929),(-14826),(-13023),(-11221),(-10118),(-8315),(-6512),(-5409),(-3606),(-1803),0,2520,10080],#[25218,7578,(-5022),(-12582),(-15102),(-14126),(-13023),(-11220),(-9418),(-8315),(-6512),(-4709),(-3606),(-1803),0,2520,10080,22680,40320],#[213809,170969,133169,100409,72689,47898,25218,7578,(-5022),(-12582),(-15102),(-14126),(-13023),(-11220),(-9418),(-8315),(-6512),(-4709),(-3606),(-1803),0,2520,10080,22680,40320],#[586106,513026,444986,381986,324026,271106,223226,180386,142586,109826,82106,57315,34635,16995,4395,(-3165),(-5685),(-4709),(-2906),(-1103),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000],#[586106,513026,444986,381986,324026,271106,223226,180386,142586,109826,82106,57315,34635,16995,4395,(-3165),(-5685),(-4709),(-2906),(-1103),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120],G7R.r4]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,5040,7681,0,0,0,701,0,0,0,12371,0,8159,0,0,0,0,0,11760,(-2268),0,0,0,0,0,12666,(-973),0,0,0,0,0,0,0,170,0,0,0,10986,0,0,0,1635,2586,16569,0,0],G7R.r34,G7R.r0,G7R.r34,G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,9476⟩
def g9Rent : Array (Array ℤ) := #[G7R.r25,G7R.r0,G7R.r25,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,5737⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,(-1610),0,0,0,0],G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,6720⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,0,(-1975),(-2301),(-2003),(-950),30751],#[0,0,5253,28807,5225,3250,3527],#[0,4622,5253,5551,13250,5502,3527],G7R.r31]
def a11v0Reserve : Array (Array ℤ) := #[#[6777],#[7054,6777,8752,9078,8780,7727,3527],#[154727,108527,70727,41327,20327,7727,3527,5502,9702,5551,5253,4200,0],G7R.r17,G7R.r9]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,0,(-2564),(-5159),(-6169),(-5657),23306],#[0,0,19728,2200,(-5657),(-6668),(-2468)],#[0,4200,4891,3701,6145,668,(-2468)],#[0,(-2564),840000,0,840000,0,840000]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-10690)],#[(-11700),(-10689),(-8125),(-5531),(-4520),(-5032),(-9232)],#[99968,62168,32768,11768,(-832),(-5032),(-2468),668,1137,2327,1636,(-2564),0],#[505636,417436,337636,266236,203236,148636,102436,64636,35236,14236,1636,(-2564),0,4200,16800,37800,67200,105000,151200],G7R.r9]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3421),(-2751),0,0,0,1443,(-237),0,(-237),(-4194),0,0,(-563),0,0,0,(-4967),31143,0,1443,(-237),0,(-237),(-4242),0,0,0,(-48),(-4371),(-3654),0,0,0,0,0,35730,0,0,0],#[0,0,0,4235,7716,0,0,0,1219,8190,0,4585,(-2975),0,24541,8779,0,0,0,3142,3134,8234,0,0,0,0,0,(-1841),15409,8779,0,0,0,3094,0,0,1170,7287,0,3682,(-3878),0,0,0,9355,2746,17569,0,0],#[0,0,0,(-1043),(-543),0,0,0,(-1226),0,0,0,(-3903),0,15229,0,0,0,0,0,(-3903),2514,0,0,0,0,0,(-5286),6561,0,0,0,0,0,0,0,(-346),0,0,0,(-3878),0,0,0,1730,(-1140),10702,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,(-4116)⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,4797,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-40320),0,0,0,0,0,0,1686,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g15Rent : Array (Array ℤ) := #[G7R.r14,G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,13440⟩
def g16Rent : Array (Array ℤ) := #[G7R.r36,G7R.r36,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,6505⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-5955),(-3606),0,0,0,588,(-6132),0,(-6132),(-5048),0,0,(-3097),0,0,0,(-7501),0,0,588,(-6132),0,(-6132),(-5097),0,0,0,(-903),(-6906),(-4508),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,2391,4323,8447,717,(-1803),0,0,4911,0,0,0,(-725),0,11086,11306,0,0,0,6902,1012,0,4911,0,0,0,(-774),0,0,2343,3420,7497,(-186),(-2706),0,0,0,0,5599,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,(-186)⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-4275),(-3606),0,0,0,588,0,0,0,(-5048),0,0,(-1417),0,0,0,(-5821),0,0,588,0,0,0,(-5097),0,0,0,(-903),(-5226),(-4508),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-129),6843,12647,3237,(-4323),0,0,7431,0,0,0,1795,0,6886,15506,0,0,0,11102,(-3188),0,7431,0,0,0,1746,0,0,(-177),5940,11697,2334,(-5226),0,0,0,0,1399,0,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,2334⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r22,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,0,178474,0,0,0,0,0,0,0,0,0,184389,0,0,0,0,0,165449,0,0,0,0,0,0,147000,175284,0,0,0,0,0,0,0,0,0,0,0,184800,0,0,0,151200,172200,184800,0,0],#[0,0,840000,0,840000,0,0,0,0,0,0,0,0,0,840000,0,0,0,0,0,840000,0,0,0,0,0,0,0,840000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840000,0,840000,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,189000⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-9240),(-10155),(-12846),(-246),0,0,(-8652),0,0,0,(-14288),0,0,(-7297),0,0,0,(-11701),0,0,(-8652),0,0,0,(-14337),0,0,3900,(-10143),(-11106),(-13748),(-1148),0,0,0,0,0,0,0,0],#[0,0,0,245,366,0,0,0,588,0,0,0,(-3606),0,17191,0,0,0,0,0,(-4217),4243,0,0,0,0,0,(-5831),8059,0,0,0,0,0,0,0,540,0,0,0,(-4508),0,0,0,2005,(-1244),0,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,(-4509)⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,none,none,none,none,none,none,some a11v0,some a11v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,some g8,some g9,some g10,none,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[394602,414762,422093,448005,423622,532062,435248,516842,488882,538399,429587,879122,424605,572520,593569,614544,415351,890653,423751,900900,3157902,748242,431311,1517727,423622,482341,488882,659400,394602,1074947,394602,614544,531487,470074,543714,1534239,394602,480994,507999,1031940,394602,1550241,394602,4880807,932206,508591,394602,1702833,435248] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-4031095),(-13920),(-66086),(-16825),(-2342027),0,0,(-114882),(-245251),(-285226),(-248856),(-119076),0,0,(-244662),(-353442),(-374022),(-353442),(-250299),(-21407),(-62087),(-282368),(-374022),(-394602),(-374022),(-286771),(-72161),(-9132),(-244662),(-353442),(-374022),(-353442),(-250347),0,0,(-114931),(-246153),(-286176),(-249759),(-119979),0,0,0,(-15186),(-67575),(-6972),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFourth
theorem branch34 (q:Equiv.Perm Cell) (hc:q 27=34) (before:∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed j) : ∀j,q j∈GridPrices.RegisteredReverseH4SevenRawPrices34Terminal.allowed j := by
 have incl : ∀ (i s:Cell),s∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed i → (i=27 ↔ s=34) → s∈GridPrices.RegisteredReverseH4SevenRawPrices34Terminal.allowed i := by decide +kernel
 intro j
 apply incl j (q j) (before j)
 constructor
 · intro e;simpa only [e] using hc
 · intro e;exact q.injective (e.trans hc.symm)
end RegisteredSevenReverseFourth

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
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
  · exact straightPriceReceipt 420 3 proj false 232 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 379 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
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
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH4SevenRawPrices34Terminal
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
end RegisteredReverseH4SevenRawPrices34Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFourth
theorem completeRegisteredBranch : CurrentH4 := by
 apply receiver
 intro q a47 a23 a35 a41 a11 a17 a44 a19 a29 a39 a20
 by_contra ng
 have high:57192 < trueScore q:=lt_of_not_ge ng
 have start:= enter q a47 a23 a35 a41 a11 a17 a44 a19 a29 a39 a20
 have initial:∀i,q i∈GridPrices.RegisteredReverseH4SevenRawPrices0First.allowed i:=by
  intro i;rw [entranceExactly];exact start i
 have raw:∀i,q i∈GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed i:=GridPrices.RegisteredReverseH4SevenRawPrices0First.coversEveryPhysicalBoard q initial high
 have exactSeats : GridPrices.RegisteredReverseH4SevenRawPrices0Terminal.allowed 27=([1,2,4,20,34]:List Cell):=by decide +kernel
 have choices:=raw 27
 rw [exactSeats] at choices
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at choices
 rcases choices with one|two|four|twenty|thirtyfour
 · exact (not_le_of_gt high) (GridPrices.RegisteredReverseH4SevenRawPrices1Terminal.capOnEveryMatchingGrid q (GridPrices.RegisteredReverseH4SevenRawPrices1First.coversEveryPhysicalBoard q (branch1 q one raw) high))
 · exact (not_le_of_gt high) (GridPrices.RegisteredReverseH4SevenRawPrices2Terminal.capOnEveryMatchingGrid q (branch2 q two raw))
 · exact (not_le_of_gt high) (GridPrices.RegisteredReverseH4SevenRawPrices4Terminal.capOnEveryMatchingGrid q (branch4 q four raw))
 · exact (not_le_of_gt high) (GridPrices.RegisteredReverseH4SevenRawPrices20Terminal.capOnEveryMatchingGrid q (branch20 q twenty raw))
 · exact (not_le_of_gt high) (GridPrices.RegisteredReverseH4SevenRawPrices34Terminal.capOnEveryMatchingGrid q (branch34 q thirtyfour raw))
end RegisteredSevenReverseFourth

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := RegisteredSevenReverseFourth.completeRegisteredBranch
