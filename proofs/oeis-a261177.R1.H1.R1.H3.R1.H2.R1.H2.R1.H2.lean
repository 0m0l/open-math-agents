import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1

open scoped BigOperators
open Finset
open scoped BigOperators
open Finset
/- A complete proof for the nonopposite child on the seven-square grid.
The known radial estimate deals with far placements of label 24; in the nearest
case a square symmetry places the two labels at 0 and 41. The six remaining physical regions have direct integer bounds from six price sheets for actual divisor centroids and seat assignments.
The registered centered reduction is due to @thehalvo; the numerical candidate
and related lower bound were previously known. The six normalized regions each attain a certified upper bound of 57184. The preexisting far-case bound remains 57192. These are upper bounds, not a proof of attainment in the neighboring family. -/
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

namespace SevenPhysicalActions
abbrev Cell := Fin 49
def x (s:Cell) : ℤ := ((s.val/7:ℕ):ℤ)-3
def y (s:Cell) : ℤ := ((s.val%7:ℕ):ℤ)-3
def r (s:Cell) : ℤ := (x s)^2+(y s)^2
def anti (c b:Cell) : ℤ := (x c+x b)^2+(y c+y b)^2
def table (k:Fin 8) : Array (Fin 49) := (#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48],#[42,43,44,45,46,47,48,35,36,37,38,39,40,41,28,29,30,31,32,33,34,21,22,23,24,25,26,27,14,15,16,17,18,19,20,7,8,9,10,11,12,13,0,1,2,3,4,5,6],#[6,5,4,3,2,1,0,13,12,11,10,9,8,7,20,19,18,17,16,15,14,27,26,25,24,23,22,21,34,33,32,31,30,29,28,41,40,39,38,37,36,35,48,47,46,45,44,43,42],#[48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],#[0,7,14,21,28,35,42,1,8,15,22,29,36,43,2,9,16,23,30,37,44,3,10,17,24,31,38,45,4,11,18,25,32,39,46,5,12,19,26,33,40,47,6,13,20,27,34,41,48],#[6,13,20,27,34,41,48,5,12,19,26,33,40,47,4,11,18,25,32,39,46,3,10,17,24,31,38,45,2,9,16,23,30,37,44,1,8,15,22,29,36,43,0,7,14,21,28,35,42],#[42,35,28,21,14,7,0,43,36,29,22,15,8,1,44,37,30,23,16,9,2,45,38,31,24,17,10,3,46,39,32,25,18,11,4,47,40,33,26,19,12,5,48,41,34,27,20,13,6],#[48,41,34,27,20,13,6,47,40,33,26,19,12,5,46,39,32,25,18,11,4,45,38,31,24,17,10,3,44,37,30,23,16,9,2,43,36,29,22,15,8,1,42,35,28,21,14,7,0]] : Array (Array (Fin 49)))[k.val]?.getD #[]
def act (k:Fin 8) (s:Cell) : Cell := ((table k)[s.val]?).getD 0
theorem choose : ∀ c b:Cell, r c=18 → anti c b=1 → ∃ k:Fin 8, act k c=0 ∧ act k b=41 := by decide +kernel
theorem invertible : ∀ k:Fin 8, ∀ a b:Cell, act k a = act k b → a=b := by
  let back (k : Fin 8) : Fin 8 := ((#[0,1,2,3,4,6,5,7] : Array (Fin 8))[k.val]?).getD 0
  have inv : ∀ k : Fin 8, ∀ s : Cell, act (back k) (act k s) = s := by
    dsimp only [back]; decide +kernel
  intro k a b h
  exact (inv k a).symm.trans ((congrArg (act (back k)) h).trans (inv k b))
theorem x0 : ∀ s:Cell, x (act 0 s) = x s := by decide +kernel
theorem y0 : ∀ s:Cell, y (act 0 s) = y s := by decide +kernel
theorem x1 : ∀ s:Cell, x (act 1 s) = -(x s) := by decide +kernel
theorem y1 : ∀ s:Cell, y (act 1 s) = y s := by decide +kernel
theorem x2 : ∀ s:Cell, x (act 2 s) = x s := by decide +kernel
theorem y2 : ∀ s:Cell, y (act 2 s) = -(y s) := by decide +kernel
theorem x3 : ∀ s:Cell, x (act 3 s) = -(x s) := by decide +kernel
theorem y3 : ∀ s:Cell, y (act 3 s) = -(y s) := by decide +kernel
theorem x4 : ∀ s:Cell, x (act 4 s) = y s := by decide +kernel
theorem y4 : ∀ s:Cell, y (act 4 s) = x s := by decide +kernel
theorem x5 : ∀ s:Cell, x (act 5 s) = y s := by decide +kernel
theorem y5 : ∀ s:Cell, y (act 5 s) = -(x s) := by decide +kernel
theorem x6 : ∀ s:Cell, x (act 6 s) = -(y s) := by decide +kernel
theorem y6 : ∀ s:Cell, y (act 6 s) = x s := by decide +kernel
theorem x7 : ∀ s:Cell, x (act 7 s) = -(y s) := by decide +kernel
theorem y7 : ∀ s:Cell, y (act 7 s) = -(x s) := by decide +kernel
theorem radial (k:Fin 8) (s:Cell) : r (act k s) = r s := by
  revert k s
  decide +kernel

/-- Entire centroid loss, not only individual radial distances, is invariant. -/
theorem centroid (k:Fin 8) {ι:Type*} (I:Finset ι) (g:ι→Cell) :
    (∑ i ∈ I, x (act k (g i)))^2+(∑ i ∈ I, y (act k (g i)))^2 =
    (∑ i ∈ I, x (g i))^2+(∑ i ∈ I, y (g i))^2 := by
  have casesAll : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by decide
  rcases casesAll k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hx : (∑ i ∈ I, x (act (0 : Fin 8) (g i))) = ∑ i ∈ I, (x (g i)) :=
      Finset.sum_congr rfl (fun i _ => x0 (g i))
    have hy : (∑ i ∈ I, y (act (0 : Fin 8) (g i))) = ∑ i ∈ I, (y (g i)) :=
      Finset.sum_congr rfl (fun i _ => y0 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (1 : Fin 8) (g i))) = ∑ i ∈ I, -(x (g i)) :=
      Finset.sum_congr rfl (fun i _ => x1 (g i))
    have hy : (∑ i ∈ I, y (act (1 : Fin 8) (g i))) = ∑ i ∈ I, (y (g i)) :=
      Finset.sum_congr rfl (fun i _ => y1 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (2 : Fin 8) (g i))) = ∑ i ∈ I, (x (g i)) :=
      Finset.sum_congr rfl (fun i _ => x2 (g i))
    have hy : (∑ i ∈ I, y (act (2 : Fin 8) (g i))) = ∑ i ∈ I, -(y (g i)) :=
      Finset.sum_congr rfl (fun i _ => y2 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (3 : Fin 8) (g i))) = ∑ i ∈ I, -(x (g i)) :=
      Finset.sum_congr rfl (fun i _ => x3 (g i))
    have hy : (∑ i ∈ I, y (act (3 : Fin 8) (g i))) = ∑ i ∈ I, -(y (g i)) :=
      Finset.sum_congr rfl (fun i _ => y3 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (4 : Fin 8) (g i))) = ∑ i ∈ I, (y (g i)) :=
      Finset.sum_congr rfl (fun i _ => x4 (g i))
    have hy : (∑ i ∈ I, y (act (4 : Fin 8) (g i))) = ∑ i ∈ I, (x (g i)) :=
      Finset.sum_congr rfl (fun i _ => y4 (g i))
    rw [hx, hy]; ring
  · have hx : (∑ i ∈ I, x (act (5 : Fin 8) (g i))) = ∑ i ∈ I, (y (g i)) :=
      Finset.sum_congr rfl (fun i _ => x5 (g i))
    have hy : (∑ i ∈ I, y (act (5 : Fin 8) (g i))) = ∑ i ∈ I, -(x (g i)) :=
      Finset.sum_congr rfl (fun i _ => y5 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (6 : Fin 8) (g i))) = ∑ i ∈ I, -(y (g i)) :=
      Finset.sum_congr rfl (fun i _ => x6 (g i))
    have hy : (∑ i ∈ I, y (act (6 : Fin 8) (g i))) = ∑ i ∈ I, (x (g i)) :=
      Finset.sum_congr rfl (fun i _ => y6 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
  · have hx : (∑ i ∈ I, x (act (7 : Fin 8) (g i))) = ∑ i ∈ I, -(y (g i)) :=
      Finset.sum_congr rfl (fun i _ => x7 (g i))
    have hy : (∑ i ∈ I, y (act (7 : Fin 8) (g i))) = ∑ i ∈ I, -(x (g i)) :=
      Finset.sum_congr rfl (fun i _ => y7 (g i))
    rw [hx, hy] <;> simp only [Finset.sum_neg_distrib] <;> ring
end SevenPhysicalActions


/- The cheaper radial invoice covers every case except the neighbor of the antipode. -/
open scoped BigOperators
open Finset
namespace SevenNonoppositeSmallOrdinary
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

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem awayFromTheAntipodalNeighbor (g:I→C) (inj:Function.Injective g)
    (corner:radial (g 47)=72) (different:antiDist (g 47) (g 23) ≠ 0)
    (notAdjacent:antiDist (g 47) (g 23) ≠ 4) : registered g ≤ 4*(57186:ℤ) := by
  let X (s : Fin 7 × Fin 7) : ℤ := 2*(s.1.val:ℤ)-((7:ℤ)-1)
  let Y (s : Fin 7 × Fin 7) : ℤ := 2*(s.2.val:ℤ)-((7:ℤ)-1)
  let R (s : Fin 7 × Fin 7) : ℤ := (X s)^2+(Y s)^2
  let labels := SevenRadialMass.labels
  let weight (i:Fin 49) : ℤ :=
    ∑ d ∈ Icc 1 24, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0
  let W := SevenRadialMass.mass
  let U (i:Fin 49) : ℤ := (#[0,192,256,560,320,1200,440,1200,864,1344,400,2952,320,1664,1984,2144,256,3056,320,3160,2224,1664,480,5112,320,800,864,2744,0,4824,0,2144,1200,720,1424,5256,0,800,1056,4408,0,5400,0,2744,3472,1056,0,6840,440] : Array ℤ)[i.val]?.getD 0
  let V (s : Fin 7 × Fin 7) : ℤ :=
    (#[9360,5420,3656,3156,3656,5420,9360,5420,2688,1380,1040,1380,2688,5420,3656,1380,392,196,392,1380,3656,3156,1040,196,0,196,1040,3156,3656,1380,392,196,392,1380,3656,5420,2688,1380,1040,1380,2688,5420,9360,5420,3656,3156,3656,5420,9360] : Array ℤ)[7*s.1.val+s.2.val]?.getD 0
  have weight_eq : ∀ i : Fin 49, weight i = W i := SevenRadialMass.massExact
  let gap (i:Fin 49) (s : Fin 7 × Fin 7) : ℤ := U i + V s - W i * R s
  have allowed : ∀ (i:Fin 49) (s:Fin 7 × Fin 7), 0 ≤ gap i s := by
    dsimp only [gap,U,V,W,R,X,Y]
    decide +kernel
  have nonneg (i:Fin 49) : 0 ≤ gap i (g i) := allowed i (g i)
  let fine (d:ℕ) : ℤ := (d.totient:ℤ) *
    ((∑ i ∈ labels d, X (g i))^2 + (∑ i ∈ labels d, Y (g i))^2)
  have fine_nonneg (d:ℕ) : 0 ≤ fine d := by
    dsimp only [fine]
    positivity
  have dissection : (∑ i, W i * R (g i)) =
      ∑ d ∈ Icc 1 24, (d.totient:ℤ)*((labels d).card:ℤ)*(∑ i ∈ labels d, R (g i)) := by
    simp only [← weight_eq,weight,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    rw [show labels d = univ.filter (fun i => i ∈ labels d) by ext; simp]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ labels d <;> simp [h]
  let e : (Fin 49) ≃ (Fin 7 × Fin 7) := Equiv.ofBijective g
    ⟨inj,(Finite.injective_iff_surjective_of_equiv finProdFinEquiv.symm).mp inj⟩
  have site : (∑ i, V (g i)) = ∑ s, V s := e.sum_comp V
  have money : (∑ i, U i) + (∑ s, V s) = (229600:ℤ) := by
    dsimp only [U,V]
    decide +kernel
  have ledger : (∑ i, gap i (g i)) = 229600 - (∑ i, W i * R (g i)) := by
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, site, money]
  have members : labels 24 = ({23,47} : Finset (Fin 49)) := by
    dsimp only [labels]
    decide +kernel
  have value : Nat.totient 24 = 8 := by decide
  have centroid24 : fine 24 = 8 * antiDist (g 47) (g 23) := by
    simp [fine,members,value,antiDist,px,py,X,Y,show (23:Fin 49) ≠ 47 by decide]
    <;> ring
  have potential : ∀ a b:C, radial a = 72 → antiDist a b ≠ 0 → antiDist a b ≠ 4 →
      229600 - gap 47 a - gap 23 b - 8 * antiDist a b ≤ 4*(57186:ℤ) := by
    dsimp only [radial,antiDist,px,py,gap,U,V,W,R,X,Y]
    decide +kernel
  have bound := potential (g 47) (g 23) corner different notAdjacent
  have pay := Finset.sum_le_univ_sum_of_nonneg (s:=({23,47}:Finset (Fin 49))) nonneg
  rw [Finset.sum_insert (by decide : (23:Fin 49) ∉ ({47}:Finset (Fin 49))),Finset.sum_singleton] at pay
  have charge : fine 24 ≤ ∑ d ∈ Icc 1 24, fine d :=
    Finset.single_le_sum (fun d _ => fine_nonneg d) (by decide : 24 ∈ Icc 1 24)
  change (∑ d ∈ Icc 1 24, (d.totient:ℤ) *
    (((labels d).card:ℤ)*(∑ i ∈ labels d, R (g i)) -
      (∑ i ∈ labels d, X (g i))^2 - (∑ i ∈ labels d, Y (g i))^2)) ≤ 4*(57186:ℤ)
  have energy : (∑ d ∈ Icc 1 24, (d.totient:ℤ) *
    (((labels d).card:ℤ)*(∑ i ∈ labels d, R (g i)) -
      (∑ i ∈ labels d, X (g i))^2 - (∑ i ∈ labels d, Y (g i))^2)) =
      (∑ i, W i * R (g i)) - ∑ d ∈ Icc 1 24, fine d := by
    rw [dissection, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [fine]
    ring
  rw [energy]
  omega

/-- The nonopposite branch reduces to the antipodal-neighbor subcase. -/
theorem wholeNonopposite (near : ∀ g:I→C, Function.Injective g →
    radial (g 47)=72 → antiDist (g 47) (g 23)=4 → registered g ≤ 4*(57192:ℤ))
    (g:I→C) (inj:Function.Injective g) (corner:radial (g 47)=72)
    (notOpp:¬ ((g 47).1.val+(g 23).1.val=6 ∧ (g 47).2.val+(g 23).2.val=6)) :
    registered g ≤ 4*(57192:ℤ) := by
  by_cases neighbor : antiDist (g 47) (g 23)=4
  · exact near g inj corner neighbor
  · have zero : ∀ a b:C, antiDist a b=0 → a.1.val+b.1.val=6 ∧ a.2.val+b.2.val=6 := by
      decide +kernel
    have away := awayFromTheAntipodalNeighbor g inj corner (fun h => notOpp (zero _ _ h)) neighbor
    omega
end SevenNonoppositeSmallOrdinary

open scoped BigOperators
open Finset
namespace SevenOneOriginalBoard
open SevenNearOriginalMessages
abbrev Q := Fin 49
abbrev C := Fin 7 × Fin 7
def idx (s:C) : Q := ⟨7*s.1.val+s.2.val,by have := s.1.isLt; have := s.2.isLt; omega⟩
theorem idxSep : ∀ a b:C, idx a=idx b → a=b := by decide +kernel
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

theorem scale (g:Q→C) : SevenNonoppositeSmallOrdinary.registered g =
    4*trueScore (fun i => idx (g i)) := by
  let q := fun i => idx (g i)
  have ex : ∀ s:C, SevenNonoppositeSmallOrdinary.px s = 2*x (idx s).val := by decide +kernel
  have ey : ∀ s:C, SevenNonoppositeSmallOrdinary.py s = 2*y (idx s).val := by decide +kernel
  have er : ∀ s:C, (SevenNonoppositeSmallOrdinary.px s)^2+(SevenNonoppositeSmallOrdinary.py s)^2=4*r (idx s).val := by decide +kernel
  change (∑ d ∈ Icc 1 24, (d.totient:ℤ)*(((st d).card:ℤ)*
      (∑ i ∈ st d, ((SevenNonoppositeSmallOrdinary.px (g i))^2+(SevenNonoppositeSmallOrdinary.py (g i))^2))-
      (∑ i ∈ st d, SevenNonoppositeSmallOrdinary.px (g i))^2-
      (∑ i ∈ st d, SevenNonoppositeSmallOrdinary.py (g i))^2)) = 4*trueScore q
  rw [trueScore,expanded,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [er]
  simp only [ex,ey,←Finset.mul_sum,trueCost,q]
  ring

theorem symmetry (q:Q→Q) (k:Fin 8) :
    trueScore (fun i => SevenPhysicalActions.act k (q i))=trueScore q := by
  have aa : ∀ s:Q, r (SevenPhysicalActions.act k s).val = r s.val :=
    SevenPhysicalActions.radial k
  have bb : ∀ d:ℕ, trueCost (fun i => SevenPhysicalActions.act k (q i)) d=trueCost q d := by
    intro d
    unfold trueCost
    have H := SevenPhysicalActions.centroid k (st d) q
    change (∑ i ∈ st d, x (SevenPhysicalActions.act k (q i)).val)^2+
      (∑ i ∈ st d, y (SevenPhysicalActions.act k (q i)).val)^2 =
      (∑ i ∈ st d, x (q i).val)^2+(∑ i ∈ st d, y (q i).val)^2 at H
    rw [H]
  simp only [trueScore,gross,aa,bb]

theorem allNear (canonical : ∀ q : Equiv.Perm (Fin 49), q 47 = 0 → q 23 = 41 →
    SevenNearOriginalMessages.trueScore q ≤ 57192) (g:Q→C) (inj:Function.Injective g)
    (corner:SevenNonoppositeSmallOrdinary.radial (g 47)=72)
    (near:SevenNonoppositeSmallOrdinary.antiDist (g 47) (g 23)=4) :
    SevenNonoppositeSmallOrdinary.registered g ≤ 4*(57192:ℤ) := by
  let q := fun i => idx (g i)
  have rc : ∀ s:C, SevenNonoppositeSmallOrdinary.radial s=72 → SevenPhysicalActions.r (idx s)=18 := by decide +kernel
  have ac : ∀ s t:C, SevenNonoppositeSmallOrdinary.antiDist s t=4 → SevenPhysicalActions.anti (idx s) (idx t)=1 := by decide +kernel
  obtain ⟨k,C0,C41⟩ := SevenPhysicalActions.choose (q 47) (q 23) (rc _ corner) (ac _ _ near)
  have oq : Function.Injective q := fun i j h => inj (idxSep _ _ h)
  have op : Function.Injective (fun i => SevenPhysicalActions.act k (q i)) :=
    fun i j h => oq (SevenPhysicalActions.invertible k _ _ h)
  let nq := fun i => SevenPhysicalActions.act k (q i)
  let eqv : Equiv.Perm Q := Equiv.ofBijective nq
    ⟨op,(Finite.injective_iff_surjective_of_equiv (Equiv.refl Q)).mp op⟩
  have H : trueScore (fun i => SevenPhysicalActions.act k (q i)) ≤ 57192 :=
    canonical eqv C0 C41
  rw [symmetry q k] at H
  rw [scale]
  change 4*trueScore q ≤ 4*(57192:ℤ)
  omega
end SevenOneOriginalBoard

theorem SevenNonoppositeSmallOrdinary.fromNear (canonical : ∀ q : Equiv.Perm (Fin 49), q 47 = 0 → q 23 = 41 →
    SevenNearOriginalMessages.trueScore q ≤ 57192) : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro g inj corner notOpp
  exact SevenNonoppositeSmallOrdinary.wholeNonopposite (SevenOneOriginalBoard.allNear canonical) g inj corner notOpp

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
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
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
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
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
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
def originalRules (k : Fin 6) : List SeatRule := match k.val with
  | 0 => [⟨47,0,true⟩,⟨23,41,true⟩,⟨35,6,false⟩,⟨35,42,false⟩,⟨35,48,false⟩]
  | 1 => [⟨47,0,true⟩,⟨23,41,true⟩,⟨35,6,true⟩]
  | 2 => [⟨47,0,true⟩,⟨23,41,true⟩,⟨35,42,true⟩]
  | 3 => [⟨47,0,true⟩,⟨23,41,true⟩,⟨35,48,true⟩,⟨41,6,false⟩,⟨41,42,false⟩]
  | 4 => [⟨47,0,true⟩,⟨23,41,true⟩,⟨35,48,true⟩,⟨41,6,true⟩]
  | _ => [⟨47,0,true⟩,⟨23,41,true⟩,⟨35,48,true⟩,⟨41,42,true⟩]
theorem physicalCover (q : Equiv.Perm Cell) (x : q 47=0) (y : q 23=41) :
    ∃ k : Fin 6,∀ v∈originalRules k,livesIn q v := by
  by_cases a : q 35=6
  · exact ⟨1,by simp [originalRules,livesIn,x,y,a]⟩
  by_cases b : q 35=42
  · exact ⟨2,by simp [originalRules,livesIn,x,y,b]⟩
  by_cases c : q 35=48
  · by_cases d : q 41=6
    · exact ⟨4,by simp [originalRules,livesIn,x,y,c,d]⟩
    by_cases e : q 41=42
    · exact ⟨5,by simp [originalRules,livesIn,x,y,c,e]⟩
    exact ⟨3,by simp [originalRules,livesIn,x,y,c,d,e]⟩
  exact ⟨0,by simp [originalRules,livesIn,x,y,a,b,c]⟩
theorem directSeatAdmission (k : Fin 6) (M : Seats)
    (test : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s =>
      !(originalRules k).all (fun v => permits v i s) || decide (s ∈ M i)))=true)
    (q : Equiv.Perm Cell) (ok : ∀v∈originalRules k,livesIn q v) (i : Cell) : q i∈M i := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp test i (List.mem_finRange i)) (q i) (List.mem_finRange (q i))
  have b : (originalRules k).all (fun v => permits v i (q i))=true :=
    List.all_eq_true.mpr (fun v hv => permitted q v (ok v hv) i)
  simpa only [b,Bool.not_true,Bool.false_or,decide_eq_true_eq] using a
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
def menus : Array (List Cell) := #[[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48],[41],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47],[0]]
def avail : Seats := fun i => (menus[(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,3,0] : Array ℕ)[i.val]?.getD 0]?).getD []
def tariff0 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,30,48,55,48,38,0],#[0,30,48,79,48,38,0],#[0,30,48,250,48,30,0]]
def ix0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
def reserve0 : Array (Array ℤ) := #[#[54],#[54,24,6,0,6,24,54],#[54,24,6,0,6,24,54,24,6,0,6,24,54],#[486,384,294,216,150,96,54,24,6,0,6,24,54,96,150,216,294,384,486]]
def group0 : Market := ⟨14,false,fun i z => ((tariff0[ix0[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve0[j]?.getD #[])[s]?).getD 0⟩
def tariff1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,34,48,54,48,30,0],#[0,30,48,54,48,30,0]]
def ix1 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve1 : Array (Array ℤ) := #[#[54],#[54,24,6,0,6,24,54],#[54,24,6,0,6,24,54,24,6,0,6,24,54],#[486,384,294,216,150,96,54,24,6,0,6,24,54,96,150,216,294,384,486]]
def group1 : Market := ⟨14,true,fun i z => ((tariff1[ix1[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve1[j]?.getD #[])[s]?).getD 0⟩
def tariff2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,39,63,79,63,59,0],#[0,39,63,253,187,59,0],#[0,39,63,121,63,39,0]]
def ix2 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve2 : Array (Array ℤ) := #[#[71],#[71,32,8,0,8,32,71],#[72,32,8,0,8,32,71,32,8,0,8,32,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648]]
def group2 : Market := ⟨15,false,fun i z => ((tariff2[ix2[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve2[j]?.getD #[])[s]?).getD 0⟩
def tariff3 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[1,40,64,72,64,40,0],#[1,40,64,72,64,60,0],#[1,40,76,72,64,40,0]]
def ix3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve3 : Array (Array ℤ) := #[#[73],#[72,33,9,1,9,33,73],#[72,32,8,0,8,32,72,33,9,1,9,33,73],#[648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648]]
def group3 : Market := ⟨15,true,fun i z => ((tariff3[ix3[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve3[j]?.getD #[])[s]?).getD 0⟩
def tariff4 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[9,17,9,0,9,17,138],#[0,16,24,33,24,16,24]]
def ix4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve4 : Array (Array ℤ) := #[#[33],#[24,16,24,33,24,16,0],#[576,400,256,144,64,16,0,16,64,144,256,400,576]]
def group4 : Market := ⟨17,false,fun i z => ((tariff4[ix4[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve4[j]?.getD #[])[s]?).getD 0⟩
def tariff5 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[7,16,8,0,8,16,32],#[0,16,24,33,24,16,25]]
def ix5 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve5 : Array (Array ℤ) := #[#[32],#[25,16,24,33,24,16,0],#[576,400,256,144,64,16,0,16,64,144,256,400,576]]
def group5 : Market := ⟨17,true,fun i z => ((tariff5[ix5[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve5[j]?.getD #[])[s]?).getD 0⟩
def tariff6 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[14,10,4,0,4,10,111],#[0,18,24,28,24,18,14]]
def ix6 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve6 : Array (Array ℤ) := #[#[28],#[14,18,24,28,24,18,0],#[648,450,288,162,72,18,0,18,72,162,288,450,648]]
def group6 : Market := ⟨19,false,fun i z => ((tariff6[ix6[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve6[j]?.getD #[])[s]?).getD 0⟩
def tariff7 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[13,10,5,0,5,10,113],#[0,18,24,28,24,18,15]]
def ix7 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve7 : Array (Array ℤ) := #[#[28],#[15,18,24,28,24,18,0],#[648,450,288,162,72,18,0,18,72,162,288,450,648]]
def group7 : Market := ⟨19,true,fun i z => ((tariff7[ix7[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve7[j]?.getD #[])[s]?).getD 0⟩
def tariff8 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[8,0,24,69,24,0,8],#[24,32,24,0,24,32,24]]
def ix8 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve8 : Array (Array ℤ) := #[#[32],#[24,32,8,0,8,32,24],#[288,200,128,72,32,8,0,8,32,72,128,200,288]]
def group8 : Market := ⟨20,false,fun i z => ((tariff8[ix8[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve8[j]?.getD #[])[s]?).getD 0⟩
def tariff9 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0]]
def ix9 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve9 : Array (Array ℤ) := #[#[0],#[0,0,0,0,0,0,0],#[288,200,128,72,32,8,0,8,32,72,128,200,288]]
def group9 : Market := ⟨20,true,fun i z => ((tariff9[ix9[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve9[j]?.getD #[])[s]?).getD 0⟩
def tariff10 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[84,72,36,0,36,72,84],#[0,36,204,84,208,36,0]]
def ix10 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve10 : Array (Array ℤ) := #[#[84],#[0,12,48,84,48,12,0],#[432,300,192,108,48,12,0,12,48,108,192,300,432]]
def group10 : Market := ⟨21,false,fun i z => ((tariff10[ix10[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve10[j]?.getD #[])[s]?).getD 0⟩
def tariff11 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[43,31,12,0,12,30,42],#[1,19,31,43,31,19,0]]
def ix11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve11 : Array (Array ℤ) := #[#[43],#[0,12,31,43,31,13,1],#[432,300,192,108,48,12,0,12,48,108,192,300,432]]
def group11 : Market := ⟨21,true,fun i z => ((tariff11[ix11[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve11[j]?.getD #[])[s]?).getD 0⟩
def tariff12 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[28,41,10,0,10,20,30],#[0,10,20,30,20,10,2]]
def ix12 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve12 : Array (Array ℤ) := #[#[30],#[2,10,20,30,20,10,0],#[360,250,160,90,40,10,0,10,40,90,160,250,360]]
def group12 : Market := ⟨22,false,fun i z => ((tariff12[ix12[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve12[j]?.getD #[])[s]?).getD 0⟩
def tariff13 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[18,10,0,6,0,10,19],#[0,9,19,13,20,9,1]]
def ix13 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve13 : Array (Array ℤ) := #[#[19],#[1,9,19,13,19,9,0],#[360,250,160,90,40,10,0,10,40,90,160,250,360]]
def group13 : Market := ⟨22,true,fun i z => ((tariff13[ix13[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve13[j]?.getD #[])[s]?).getD 0⟩
def tariff14 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[42,22,0,3,0,22,82],#[0,22,49,40,49,22,2]]
def ix14 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve14 : Array (Array ℤ) := #[#[43],#[2,22,44,40,44,22,0],#[792,550,352,198,88,22,0,22,88,198,352,550,792]]
def group14 : Market := ⟨23,false,fun i z => ((tariff14[ix14[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve14[j]?.getD #[])[s]?).getD 0⟩
def tariff15 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[41,22,0,3,0,22,44],#[0,22,44,40,44,22,3]]
def ix15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve15 : Array (Array ℤ) := #[#[43],#[3,22,44,40,44,22,0],#[792,550,352,198,88,22,0,22,88,198,352,550,792]]
def group15 : Market := ⟨23,true,fun i z => ((tariff15[ix15[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve15[j]?.getD #[])[s]?).getD 0⟩
def bookData : Array (Option Market) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some group0,some group1,some group2,some group3,none,none,some group4,some group5,none,none,some group6,some group7,some group8,some group9,some group10,some group11,some group12,some group13,some group14,some group15,none,none]
def book : Book := fun d a => (bookData[2*d+(if a then 1 else 0)]?).join
def row : Cell → ℤ := fun i => (#[0,48,64,136,80,302,106,302,218,338,96,721,80,466,562,538,81,747,91,781,654,448,138,2613,80,202,218,707,0,1349,0,538,302,216,358,1267,0,238,266,1229,0,1493,0,680,891,310,0,4050,106] : Array ℤ)[i.val]?.getD 0
def col : Cell → ℤ := fun i => (#[0,1372,912,787,912,1372,2197,1372,670,349,260,349,670,1372,912,349,98,49,98,349,912,787,260,49,0,49,260,787,912,349,98,49,98,349,912,1372,670,349,260,349,670,0,2198,1372,912,787,912,1372,2197] : Array ℤ)[i.val]?.getD 0
def payAt (j : ℕ) : Bool := safeEntry 1 avail (j/2) (decide (j%2=1)) (book (j/2) (decide (j%2=1)))
def earns (i : Cell) := (avail i).all (fun s => decide ((1:ℤ)*value W i.val*r s.val+totalRent book i s ≤ row i+col s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem covers : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s => !(originalRules 0).all (fun v => permits v i s) || decide (s ∈ avail i)))=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment0 : ((List.range 4).map (fun h => h+2)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance0 : ((List.finRange 49).filter (fun i => i.val/7=0)).all earns=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment1 : ((List.range 4).map (fun h => h+6)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance1 : ((List.finRange 49).filter (fun i => i.val/7=1)).all earns=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment2 : ((List.range 4).map (fun h => h+10)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance2 : ((List.finRange 49).filter (fun i => i.val/7=2)).all earns=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment3 : ((List.range 4).map (fun h => h+14)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance3 : ((List.finRange 49).filter (fun i => i.val/7=3)).all earns=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment4 : ((List.range 4).map (fun h => h+18)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance4 : ((List.finRange 49).filter (fun i => i.val/7=4)).all earns=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment5 : ((List.range 4).map (fun h => h+22)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance5 : ((List.finRange 49).filter (fun i => i.val/7=5)).all earns=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment6 : ((List.range 4).map (fun h => h+26)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance6 : ((List.finRange 49).filter (fun i => i.val/7=6)).all earns=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment7 : ((List.range 4).map (fun h => h+30)).all payAt=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment8 : ((List.range 4).map (fun h => h+34)).all payAt=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment9 : ((List.range 4).map (fun h => h+38)).all payAt=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment10 : ((List.range 4).map (fun h => h+42)).all payAt=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment11 : ((List.range 4).map (fun h => h+46)).all payAt=true := by decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell0
theorem closes (q : Equiv.Perm Cell) (ok : ∀v∈originalRules 0,livesIn q v) : trueScore q ≤ 57184 := by
  apply trueBoardUpper 1 avail book row col 57184 _ _ _ (by decide) q (directSeatAdmission 0 avail covers q ok)
  · intro d hd a
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    let j := 2*d+(if a then 1 else 0)
    have bounds : 2 ≤ j ∧ j<50 := by cases a <;> simp only [j,Bool.false_eq_true,if_false,if_true] <;> omega
    have actual : payAt j=true := by
      by_cases b0 : j<6
      · apply List.all_eq_true.mp payment0 j
        exact List.mem_map.mpr ⟨j-2,List.mem_range.mpr (by omega),by omega⟩
      by_cases b1 : j<10
      · apply List.all_eq_true.mp payment1 j
        exact List.mem_map.mpr ⟨j-6,List.mem_range.mpr (by omega),by omega⟩
      by_cases b2 : j<14
      · apply List.all_eq_true.mp payment2 j
        exact List.mem_map.mpr ⟨j-10,List.mem_range.mpr (by omega),by omega⟩
      by_cases b3 : j<18
      · apply List.all_eq_true.mp payment3 j
        exact List.mem_map.mpr ⟨j-14,List.mem_range.mpr (by omega),by omega⟩
      by_cases b4 : j<22
      · apply List.all_eq_true.mp payment4 j
        exact List.mem_map.mpr ⟨j-18,List.mem_range.mpr (by omega),by omega⟩
      by_cases b5 : j<26
      · apply List.all_eq_true.mp payment5 j
        exact List.mem_map.mpr ⟨j-22,List.mem_range.mpr (by omega),by omega⟩
      by_cases b6 : j<30
      · apply List.all_eq_true.mp payment6 j
        exact List.mem_map.mpr ⟨j-26,List.mem_range.mpr (by omega),by omega⟩
      by_cases b7 : j<34
      · apply List.all_eq_true.mp payment7 j
        exact List.mem_map.mpr ⟨j-30,List.mem_range.mpr (by omega),by omega⟩
      by_cases b8 : j<38
      · apply List.all_eq_true.mp payment8 j
        exact List.mem_map.mpr ⟨j-34,List.mem_range.mpr (by omega),by omega⟩
      by_cases b9 : j<42
      · apply List.all_eq_true.mp payment9 j
        exact List.mem_map.mpr ⟨j-38,List.mem_range.mpr (by omega),by omega⟩
      by_cases b10 : j<46
      · apply List.all_eq_true.mp payment10 j
        exact List.mem_map.mpr ⟨j-42,List.mem_range.mpr (by omega),by omega⟩
      have b11 : j<50 := bounds.2
      apply List.all_eq_true.mp payment11 j
      exact List.mem_map.mpr ⟨j-46,List.mem_range.mpr (by omega),by omega⟩
    have oddIndex : (2*d+1)/2=d := by omega
    cases a <;> simpa [payAt,j,oddIndex] using actual
  · intro i s hs
    have b : i.val/7 < 7 := by have := i.isLt; omega
    have e : earns i=true := by
      interval_cases h : i.val/7
      · exact List.all_eq_true.mp balance0 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance1 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance2 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance3 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance4 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance5 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance6 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · decide +kernel
end BoardCell0
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
def menus : Array (List Cell) := #[[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48],[41],[6],[0]]
def avail : Seats := fun i => (menus[(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,3,0] : Array ℕ)[i.val]?.getD 0]?).getD []
def tariff0 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[27,25,23,19,23,25,0],#[33,31,29,25,20,9,0],#[33,138,29,25,20,5,0],#[33,31,29,27,21,17,0],#[33,35,33,30,24,14,0]]
def ix0 : Array ℕ := #[0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
def reserve0 : Array (Array ℤ) := #[#[58],#[31,33,35,40,46,55,64],#[2,0,2,7,13,23,31,33,35,40,46,56,64],#[98,72,50,32,18,8,2,0,2,8,18,29,31,33,35,41,51,62,64],#[288,242,200,162,128,98,72,50,32,18,8,2,0,2,8,18,29,31,33,35,41,51,62,64,66],#[648,578,512,450,392,338,288,242,200,162,128,98,72,50,32,18,8,2,0,2,8,18,32,35,33,35,41,51,65,83,105],#[648,578,512,450,392,338,288,242,200,162,128,98,72,50,32,18,8,2,0,2,8,18,32,35,33,35,41,51,65,83,105,131,161,195,233,275,321],#[1152,1058,968,882,800,722,648,578,512,450,392,338,288,242,200,162,128,98,72,50,32,18,8,2,0,2,8,18,32,50,72,98,128,162,200,242,288,338,392,450,512,578,648],#[1152,1058,968,882,800,722,648,578,512,450,392,338,288,242,200,162,128,98,72,50,32,18,8,2,0,2,8,18,32,50,72,98,128,162,200,242,288,338,392,450,512,578,648,722,800,882,968,1058,1152]]
def group0 : Market := ⟨6,false,fun i z => ((tariff0[ix0[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve0[j]?.getD #[])[s]?).getD 0⟩
def tariff1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[6,6,4,0,3,6,6],#[0,2,6,88,80,6,6],#[0,2,6,8,9,6,6],#[0,2,4,6,4,0,0],#[0,2,134,196,6,4,0]]
def ix1 : Array ℕ := #[0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
def reserve1 : Array (Array ℤ) := #[#[6],#[0,0,2,6,4,2,0],#[0,0,2,6,4,2,0,0,2,6,4,2,0],#[0,0,2,6,4,2,0,0,2,6,4,2,0,2,8,18,32,50,72],#[72,50,32,18,8,2,0,0,2,6,4,2,0,0,2,6,4,2,0,2,8,18,32,50,72],#[288,242,200,162,128,98,72,50,32,18,8,2,0,2,6,8,4,2,0,2,8,18,32,50,72,98,128,162,200,242,288],#[648,578,512,450,392,338,288,242,200,162,128,98,72,50,32,18,8,2,0,2,6,8,4,2,0,2,8,18,32,50,72,98,128,162,200,242,288],#[1152,1058,968,882,800,722,648,578,512,450,392,338,288,242,200,162,128,98,72,50,32,18,8,2,0,2,8,18,32,50,72,98,128,162,200,242,288,338,392,450,512,578,648],#[1152,1058,968,882,800,722,648,578,512,450,392,338,288,242,200,162,128,98,72,50,32,18,8,2,0,2,8,18,32,50,72,98,128,162,200,242,288,338,392,450,512,578,648,722,800,882,968,1058,1152]]
def group1 : Market := ⟨6,true,fun i z => ((tariff1[ix1[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve1[j]?.getD #[])[s]?).getD 0⟩
def tariff2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[4,8,4,0,4,8,2],#[8,12,8,4,8,4,0],#[8,12,8,12,8,4,0],#[8,12,9,13,9,5,0]]
def ix2 : Array ℕ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve2 : Array (Array ℤ) := #[#[16],#[12,8,12,16,12,16,20],#[4,0,4,8,12,8,12,8,12,16,20,16,20],#[144,100,64,36,16,4,0,4,8,12,8,12,8,12,16,20,16,20,16],#[576,484,400,324,256,196,144,100,64,36,16,4,0,4,9,13,9,12,8,12,24,44,72,108,152],#[1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576],#[1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576,676,784,900,1024,1156,1296]]
def group2 : Market := ⟨8,false,fun i z => ((tariff2[ix2[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve2[j]?.getD #[])[s]?).getD 0⟩
def tariff3 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[3,1,5,1,2,0,2],#[1,44,0,12,0,2,0],#[1,3,0,3,0,2,0],#[1,3,14,18,102,2,0]]
def ix3 : Array ℕ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve3 : Array (Array ℤ) := #[#[3],#[0,2,0,2,1,3,1],#[0,2,0,2,0,2,1,3,1,3,1,4,2],#[144,100,64,36,16,4,0,2,0,2,0,2,1,3,1,3,1,4,2],#[576,484,400,324,256,196,144,100,64,36,16,4,0,2,6,18,7,3,1,5,17,37,65,101,145],#[1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576],#[1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576,676,784,900,1024,1156,1296]]
def group3 : Market := ⟨8,true,fun i z => ((tariff3[ix3[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve3[j]?.getD #[])[s]?).getD 0⟩
def tariff4 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,0,11,6,11,0,0],#[0,6,12,12,12,136,6],#[0,0,6,6,6,0,0],#[0,0,6,12,6,0,0]]
def ix4 : Array ℕ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0]
def reserve4 : Array (Array ℤ) := #[#[6],#[6,6,0,0,0,6,6],#[6,6,0,0,0,6,6,0,0,0,6,24,54],#[54,24,6,0,0,6,12,6,0,0,6,24,54,96,150,216,294,384,486],#[486,384,294,216,150,96,54,24,6,0,0,6,12,6,0,0,6,24,54,96,150,216,294,384,486],#[1350,1176,1014,864,726,600,486,384,294,216,150,96,54,24,6,0,6,24,54,96,150,216,294,384,486,600,726,864,1014,1176,1350]]
def group4 : Market := ⟨9,true,fun i z => ((tariff4[ix4[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve4[j]?.getD #[])[s]?).getD 0⟩
def tariff5 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[6,5,1,0,3,6,4],#[2,1,49,7,43,2,0],#[2,5,18,21,17,5,0],#[2,5,17,21,104,12,0]]
def ix5 : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve5 : Array (Array ℤ) := #[#[8],#[2,4,8,9,6,3,4],#[0,4,9,21,9,5,2,6,11,14,10,7,4],#[144,100,64,36,16,4,0,4,16,21,9,5,2,6,18,38,66,102,146],#[576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576]]
def group5 : Market := ⟨10,false,fun i z => ((tariff5[ix5[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve5[j]?.getD #[])[s]?).getD 0⟩
def tariff6 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,52,96,132,160,180,192]]
def ix6 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve6 : Array (Array ℤ) := #[#[196],#[196,144,100,64,36,16,4],#[576,484,400,324,256,196,144,100,64,36,16,4,0],#[576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144],#[576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576]]
def group6 : Market := ⟨12,false,fun i z => ((tariff6[ix6[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve6[j]?.getD #[])[s]?).getD 0⟩
def tariff7 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[144,140,128,108,80,44,0]]
def ix7 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve7 : Array (Array ℤ) := #[#[144],#[0,4,16,36,64,100,144],#[144,100,64,36,16,4,0,4,16,36,64,100,144],#[576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144],#[576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576]]
def group7 : Market := ⟨12,true,fun i z => ((tariff7[ix7[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve7[j]?.getD #[])[s]?).getD 0⟩
def tariff8 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[2,0,5,1,5,0,1],#[3,0,4,2,4,0,1],#[2,3,13,5,13,3,0]]
def ix8 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0]
def reserve8 : Array (Array ℤ) := #[#[4],#[2,4,0,3,2,5,4],#[108,48,12,0,3,13,5,13,3,2,14,50,110],#[972,768,588,432,300,192,108,48,12,0,12,48,108,192,300,432,588,768,972]]
def group8 : Market := ⟨13,false,fun i z => ((tariff8[ix8[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve8[j]?.getD #[])[s]?).getD 0⟩
def tariff9 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,0,5,1,5,0,3],#[3,0,4,4,4,0,3],#[0,3,1,5,5,3,0]]
def ix9 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0]
def reserve9 : Array (Array ℤ) := #[#[4],#[4,4,0,3,0,4,1],#[108,48,12,0,3,5,5,1,3,0,12,48,108],#[972,768,588,432,300,192,108,48,12,0,12,48,108,192,300,432,588,768,972]]
def group9 : Market := ⟨13,true,fun i z => ((tariff9[ix9[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve9[j]?.getD #[])[s]?).getD 0⟩
def tariff10 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[2,30,48,54,48,30,0],#[2,30,48,270,48,30,0]]
def ix10 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve10 : Array (Array ℤ) := #[#[56],#[54,26,8,2,8,26,56],#[54,24,6,0,6,24,54,26,8,2,8,26,56],#[486,384,294,216,150,96,54,24,6,0,6,24,54,96,150,216,294,384,486]]
def group10 : Market := ⟨14,false,fun i z => ((tariff10[ix10[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve10[j]?.getD #[])[s]?).getD 0⟩
def tariff11 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,30,48,54,48,44,0],#[0,30,48,80,48,32,0],#[0,30,48,54,48,30,0]]
def ix11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
def reserve11 : Array (Array ℤ) := #[#[54],#[54,24,6,0,6,24,54],#[54,24,6,0,6,24,54,24,6,0,6,24,54],#[486,384,294,216,150,96,54,24,6,0,6,24,54,96,150,216,294,384,486]]
def group11 : Market := ⟨14,true,fun i z => ((tariff11[ix11[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve11[j]?.getD #[])[s]?).getD 0⟩
def tariff12 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,64,48,56,48,64,0],#[0,24,149,56,48,24,0],#[0,24,48,56,48,24,0]]
def ix12 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve12 : Array (Array ℤ) := #[#[56],#[56,32,8,0,8,32,56],#[72,32,8,0,8,32,56,32,8,0,8,32,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648]]
def group12 : Market := ⟨15,false,fun i z => ((tariff12[ix12[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve12[j]?.getD #[])[s]?).getD 0⟩
def tariff13 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,24,48,63,48,24,0],#[0,24,48,63,152,24,0],#[0,24,76,56,76,24,0]]
def ix13 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve13 : Array (Array ℤ) := #[#[56],#[56,32,8,0,8,32,56],#[72,32,8,0,8,32,56,32,8,0,8,32,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648]]
def group13 : Market := ⟨15,true,fun i z => ((tariff13[ix13[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve13[j]?.getD #[])[s]?).getD 0⟩
def tariff14 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,81,64,72,64,72,64],#[0,71,64,80,64,79,64]]
def ix14 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve14 : Array (Array ℤ) := #[#[136],#[136,96,72,64,72,64,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648]]
def group14 : Market := ⟨16,false,fun i z => ((tariff14[ix14[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve14[j]?.getD #[])[s]?).getD 0⟩
def tariff15 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,40,64,72,64,82,56],#[0,92,64,72,64,64,56]]
def ix15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve15 : Array (Array ℤ) := #[#[128],#[128,88,64,56,64,64,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648]]
def group15 : Market := ⟨16,true,fun i z => ((tariff15[ix15[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve15[j]?.getD #[])[s]?).getD 0⟩
def tariff16 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[15,24,8,0,8,24,40],#[0,16,32,40,32,16,25]]
def ix16 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve16 : Array (Array ℤ) := #[#[40],#[25,16,32,40,32,16,0],#[576,400,256,144,64,16,0,16,64,144,256,400,576]]
def group16 : Market := ⟨17,false,fun i z => ((tariff16[ix16[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve16[j]?.getD #[])[s]?).getD 0⟩
def tariff17 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[15,24,8,0,8,24,40],#[0,16,32,40,32,16,25]]
def ix17 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve17 : Array (Array ℤ) := #[#[40],#[25,16,32,40,32,16,0],#[576,400,256,144,64,16,0,16,64,144,256,400,576]]
def group17 : Market := ⟨17,true,fun i z => ((tariff17[ix17[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve17[j]?.getD #[])[s]?).getD 0⟩
def tariff18 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,66,120,162,192,210,216]]
def ix18 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve18 : Array (Array ℤ) := #[#[216],#[216,150,96,54,24,6,0],#[216,150,96,54,24,6,0,6,24,54,96,150,216]]
def group18 : Market := ⟨18,false,fun i z => ((tariff18[ix18[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve18[j]?.getD #[])[s]?).getD 0⟩
def tariff19 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[216,210,192,162,120,66,0]]
def ix19 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve19 : Array (Array ℤ) := #[#[216],#[0,6,24,54,96,150,216],#[216,150,96,54,24,6,0,6,24,54,96,150,216]]
def group19 : Market := ⟨18,true,fun i z => ((tariff19[ix19[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve19[j]?.getD #[])[s]?).getD 0⟩
def tariff20 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[25,22,4,0,4,22,40],#[0,18,36,40,36,18,15]]
def ix20 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve20 : Array (Array ℤ) := #[#[40],#[15,18,36,40,36,18,0],#[648,450,288,162,72,18,0,18,72,162,288,450,648]]
def group20 : Market := ⟨19,false,fun i z => ((tariff20[ix20[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve20[j]?.getD #[])[s]?).getD 0⟩
def tariff21 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[25,22,4,0,4,22,124],#[0,18,36,40,36,18,15]]
def ix21 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve21 : Array (Array ℤ) := #[#[40],#[15,18,36,40,36,18,0],#[648,450,288,162,72,18,0,18,72,162,288,450,648]]
def group21 : Market := ⟨19,true,fun i z => ((tariff21[ix21[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve21[j]?.getD #[])[s]?).getD 0⟩
def tariff22 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[18,10,2,0,8,16,19],#[0,3,11,19,17,9,1]]
def ix22 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve22 : Array (Array ℤ) := #[#[19],#[1,9,17,19,11,3,0],#[288,200,128,72,32,8,0,8,32,72,128,200,288]]
def group22 : Market := ⟨20,false,fun i z => ((tariff22[ix22[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve22[j]?.getD #[])[s]?).getD 0⟩
def tariff23 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[16,8,0,85,16,8,16],#[0,8,0,8,16,8,0]]
def ix23 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve23 : Array (Array ℤ) := #[#[16],#[0,8,16,8,0,8,0],#[288,200,128,72,32,8,0,8,32,72,128,200,288]]
def group23 : Market := ⟨20,true,fun i z => ((tariff23[ix23[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve23[j]?.getD #[])[s]?).getD 0⟩
def tariff24 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[39,27,12,0,12,25,37],#[2,16,28,40,188,16,0]]
def ix24 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve24 : Array (Array ℤ) := #[#[39],#[0,12,28,40,28,14,2],#[432,300,192,108,48,12,0,12,48,108,192,300,432]]
def group24 : Market := ⟨21,false,fun i z => ((tariff24[ix24[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve24[j]?.getD #[])[s]?).getD 0⟩
def tariff25 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[55,43,12,0,29,43,55],#[0,32,43,55,43,31,0]]
def ix25 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve25 : Array (Array ℤ) := #[#[55],#[0,12,43,55,43,12,0],#[432,300,192,108,48,12,0,12,48,108,192,300,432]]
def group25 : Market := ⟨21,true,fun i z => ((tariff25[ix25[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve25[j]?.getD #[])[s]?).getD 0⟩
def tariff26 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[16,30,10,0,14,24,14],#[10,0,15,25,15,7,8]]
def ix26 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve26 : Array (Array ℤ) := #[#[24],#[8,7,15,25,10,0,10],#[360,250,160,90,40,10,0,10,40,90,160,250,360]]
def group26 : Market := ⟨22,false,fun i z => ((tariff26[ix26[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve26[j]?.getD #[])[s]?).getD 0⟩
def tariff27 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,10,0,8,0,10,0],#[10,0,10,32,10,0,10]]
def ix27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve27 : Array (Array ℤ) := #[#[10],#[10,0,10,20,10,0,10],#[360,250,160,90,40,10,0,10,40,90,160,250,360]]
def group27 : Market := ⟨22,true,fun i z => ((tariff27[ix27[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve27[j]?.getD #[])[s]?).getD 0⟩
def tariff28 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[42,22,0,4,0,22,44],#[0,22,48,40,48,22,2]]
def ix28 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve28 : Array (Array ℤ) := #[#[44],#[2,22,44,40,44,22,0],#[792,550,352,198,88,22,0,22,88,198,352,550,792]]
def group28 : Market := ⟨23,false,fun i z => ((tariff28[ix28[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve28[j]?.getD #[])[s]?).getD 0⟩
def tariff29 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[42,22,0,4,0,22,44],#[0,22,48,40,48,22,2]]
def ix29 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve29 : Array (Array ℤ) := #[#[44],#[2,22,44,40,44,22,0],#[792,550,352,198,88,22,0,22,88,198,352,550,792]]
def group29 : Market := ⟨23,true,fun i z => ((tariff29[ix29[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve29[j]?.getD #[])[s]?).getD 0⟩
def tariff30 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0]]
def ix30 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve30 : Array (Array ℤ) := #[#[8],#[288,200,128,72,32,8,0],#[288,200,128,72,32,8,0,8,32,72,128,200,288]]
def group30 : Market := ⟨24,false,fun i z => ((tariff30[ix30[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve30[j]?.getD #[])[s]?).getD 0⟩
def bookData : Array (Option Market) := #[none,none,none,none,none,none,none,none,none,none,none,none,some group0,some group1,none,none,some group2,some group3,none,some group4,some group5,none,none,none,some group6,some group7,some group8,some group9,some group10,some group11,some group12,some group13,some group14,some group15,some group16,some group17,some group18,some group19,some group20,some group21,some group22,some group23,some group24,some group25,some group26,some group27,some group28,some group29,some group30,none]
def book : Book := fun d a => (bookData[2*d+(if a then 1 else 0)]?).join
def row : Cell → ℤ := fun i => (#[0,48,65,137,81,329,107,307,218,344,97,1053,82,468,548,668,89,1178,104,807,627,434,139,2613,81,202,218,708,0,1256,0,669,304,225,360,3654,0,251,273,1114,0,1400,0,685,882,310,0,4050,107] : Array ℤ)[i.val]?.getD 0
def col : Cell → ℤ := fun i => (#[0,1366,912,787,912,1367,0,1366,670,348,259,348,670,1366,910,348,98,49,98,348,910,785,259,49,0,49,259,785,910,348,98,49,98,348,910,1373,670,348,259,348,670,0,2290,1375,910,787,910,1365,2290] : Array ℤ)[i.val]?.getD 0
def payAt (j : ℕ) : Bool := safeEntry 1 avail (j/2) (decide (j%2=1)) (book (j/2) (decide (j%2=1)))
def earns (i : Cell) := (avail i).all (fun s => decide ((1:ℤ)*value W i.val*r s.val+totalRent book i s ≤ row i+col s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem covers : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s => !(originalRules 1).all (fun v => permits v i s) || decide (s ∈ avail i)))=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment0 : ((List.range 4).map (fun h => h+2)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance0 : ((List.finRange 49).filter (fun i => i.val/7=0)).all earns=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment1 : ((List.range 4).map (fun h => h+6)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance1 : ((List.finRange 49).filter (fun i => i.val/7=1)).all earns=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment2 : ((List.range 4).map (fun h => h+10)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance2 : ((List.finRange 49).filter (fun i => i.val/7=2)).all earns=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment3 : ((List.range 4).map (fun h => h+14)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance3 : ((List.finRange 49).filter (fun i => i.val/7=3)).all earns=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment4 : ((List.range 4).map (fun h => h+18)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance4 : ((List.finRange 49).filter (fun i => i.val/7=4)).all earns=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment5 : ((List.range 4).map (fun h => h+22)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance5 : ((List.finRange 49).filter (fun i => i.val/7=5)).all earns=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment6 : ((List.range 4).map (fun h => h+26)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance6 : ((List.finRange 49).filter (fun i => i.val/7=6)).all earns=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment7 : ((List.range 4).map (fun h => h+30)).all payAt=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment8 : ((List.range 4).map (fun h => h+34)).all payAt=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment9 : ((List.range 4).map (fun h => h+38)).all payAt=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment10 : ((List.range 4).map (fun h => h+42)).all payAt=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment11 : ((List.range 4).map (fun h => h+46)).all payAt=true := by decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell1
theorem closes (q : Equiv.Perm Cell) (ok : ∀v∈originalRules 1,livesIn q v) : trueScore q ≤ 57184 := by
  apply trueBoardUpper 1 avail book row col 57184 _ _ _ (by decide) q (directSeatAdmission 1 avail covers q ok)
  · intro d hd a
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    let j := 2*d+(if a then 1 else 0)
    have bounds : 2 ≤ j ∧ j<50 := by cases a <;> simp only [j,Bool.false_eq_true,if_false,if_true] <;> omega
    have actual : payAt j=true := by
      by_cases b0 : j<6
      · apply List.all_eq_true.mp payment0 j
        exact List.mem_map.mpr ⟨j-2,List.mem_range.mpr (by omega),by omega⟩
      by_cases b1 : j<10
      · apply List.all_eq_true.mp payment1 j
        exact List.mem_map.mpr ⟨j-6,List.mem_range.mpr (by omega),by omega⟩
      by_cases b2 : j<14
      · apply List.all_eq_true.mp payment2 j
        exact List.mem_map.mpr ⟨j-10,List.mem_range.mpr (by omega),by omega⟩
      by_cases b3 : j<18
      · apply List.all_eq_true.mp payment3 j
        exact List.mem_map.mpr ⟨j-14,List.mem_range.mpr (by omega),by omega⟩
      by_cases b4 : j<22
      · apply List.all_eq_true.mp payment4 j
        exact List.mem_map.mpr ⟨j-18,List.mem_range.mpr (by omega),by omega⟩
      by_cases b5 : j<26
      · apply List.all_eq_true.mp payment5 j
        exact List.mem_map.mpr ⟨j-22,List.mem_range.mpr (by omega),by omega⟩
      by_cases b6 : j<30
      · apply List.all_eq_true.mp payment6 j
        exact List.mem_map.mpr ⟨j-26,List.mem_range.mpr (by omega),by omega⟩
      by_cases b7 : j<34
      · apply List.all_eq_true.mp payment7 j
        exact List.mem_map.mpr ⟨j-30,List.mem_range.mpr (by omega),by omega⟩
      by_cases b8 : j<38
      · apply List.all_eq_true.mp payment8 j
        exact List.mem_map.mpr ⟨j-34,List.mem_range.mpr (by omega),by omega⟩
      by_cases b9 : j<42
      · apply List.all_eq_true.mp payment9 j
        exact List.mem_map.mpr ⟨j-38,List.mem_range.mpr (by omega),by omega⟩
      by_cases b10 : j<46
      · apply List.all_eq_true.mp payment10 j
        exact List.mem_map.mpr ⟨j-42,List.mem_range.mpr (by omega),by omega⟩
      have b11 : j<50 := bounds.2
      apply List.all_eq_true.mp payment11 j
      exact List.mem_map.mpr ⟨j-46,List.mem_range.mpr (by omega),by omega⟩
    have oddIndex : (2*d+1)/2=d := by omega
    cases a <;> simpa [payAt,j,oddIndex] using actual
  · intro i s hs
    have b : i.val/7 < 7 := by have := i.isLt; omega
    have e : earns i=true := by
      interval_cases h : i.val/7
      · exact List.all_eq_true.mp balance0 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance1 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance2 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance3 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance4 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance5 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance6 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · decide +kernel
end BoardCell1
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
def menus : Array (List Cell) := #[[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47, 48],[41],[42],[0]]
def avail : Seats := fun i => (menus[(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,3,0] : Array ℕ)[i.val]?.getD 0]?).getD []
def tariff0 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[4,8,4,0,4,8,12],#[0,4,8,12,16,19,173],#[0,4,8,12,152,19,8],#[0,4,8,12,16,12,8],#[0,4,252,20,16,12,8]]
def ix0 : Array ℕ := #[0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
def reserve0 : Array (Array ℤ) := #[#[24],#[20,16,20,24,20,16,12],#[20,16,20,24,20,16,12,8,12,16,12,8,4],#[20,16,20,24,20,16,12,8,12,16,12,8,4,0,4,16,36,64,100],#[160,116,80,52,32,20,16,20,24,20,16,12,8,12,16,12,8,4,0,4,16,36,64,100,144],#[584,492,408,332,264,204,152,108,72,44,24,12,8,12,16,20,8,4,0,4,16,36,64,100,144,196,256,324,400,484,576],#[1304,1164,1032,908,792,684,584,492,408,332,264,204,152,108,72,44,24,12,8,12,16,20,8,4,0,4,16,36,64,100,144,196,256,324,400,484,576],#[2304,2116,1936,1764,1600,1444,1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576,676,784,900,1024,1156,1296],#[2304,2116,1936,1764,1600,1444,1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576,676,784,900,1024,1156,1296,1444,1600,1764,1936,2116,2304]]
def group0 : Market := ⟨6,false,fun i z => ((tariff0[ix0[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve0[j]?.getD #[])[s]?).getD 0⟩
def tariff1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[58,54,49,38,50,13,0],#[82,191,177,61,81,13,0],#[82,264,73,53,40,5,0],#[82,78,73,61,287,28,0],#[82,86,333,70,50,28,0]]
def ix1 : Array ℕ := #[0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
def reserve1 : Array (Array ℤ) := #[#[140],#[82,86,91,103,116,136,164],#[0,4,9,21,41,69,82,86,91,103,123,151,164],#[144,100,64,36,16,4,0,4,16,36,64,77,82,86,98,118,146,159,164],#[576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,77,82,86,98,118,146,159,164],#[1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,86,82,86,98,118,146,182,226],#[1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,86,82,86,98,118,146,182,226,278,338,406,482,566,658],#[2304,2116,1936,1764,1600,1444,1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576,676,784,900,1024,1156,1296],#[2304,2116,1936,1764,1600,1444,1296,1156,1024,900,784,676,576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576,676,784,900,1024,1156,1296,1444,1600,1764,1936,2116,2304]]
def group1 : Market := ⟨6,true,fun i z => ((tariff1[ix1[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve1[j]?.getD #[])[s]?).getD 0⟩
def tariff2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[17,18,21,9,0,19,15],#[35,104,17,38,18,10,0],#[35,27,17,18,18,10,0],#[35,27,252,27,221,10,0]]
def ix2 : Array ℕ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve2 : Array (Array ℤ) := #[#[51],#[35,35,34,42,52,60,62],#[0,8,18,18,17,25,35,43,45,44,52,60,70],#[288,200,128,72,32,8,0,8,18,18,17,25,35,43,45,44,52,60,70],#[1152,968,800,648,512,392,288,200,128,72,32,8,0,8,18,27,35,27,35,43,67,107,163,235,323],#[2592,2312,2048,1800,1568,1352,1152,968,800,648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648,800,968,1152],#[2592,2312,2048,1800,1568,1352,1152,968,800,648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648,800,968,1152,1352,1568,1800,2048,2312,2592]]
def group2 : Market := ⟨8,true,fun i z => ((tariff2[ix2[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve2[j]?.getD #[])[s]?).getD 0⟩
def tariff3 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[3,0,11,8,5,0,1],#[7,19,15,12,9,4,0],#[3,0,11,8,25,0,1],#[6,3,66,11,15,3,0]]
def ix3 : Array ℕ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0]
def reserve3 : Array (Array ℤ) := #[#[10],#[7,11,0,3,6,10,14],#[109,49,13,1,0,3,8,11,0,3,6,11,14],#[972,768,588,432,300,192,108,48,12,0,3,15,11,15,3,6,18,54,114],#[972,768,588,432,300,192,108,48,12,0,3,15,11,15,3,6,18,54,114,198,306,438,594,774,978],#[2700,2352,2028,1728,1452,1200,972,768,588,432,300,192,108,48,12,0,12,48,108,192,300,432,588,768,972,1200,1452,1728,2028,2352,2700]]
def group3 : Market := ⟨9,true,fun i z => ((tariff3[ix3[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve3[j]?.getD #[])[s]?).getD 0⟩
def tariff4 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[8,7,5,0,5,7,6],#[3,4,8,7,7,2,0],#[2,4,11,10,9,1,0],#[2,1,9,17,9,1,0]]
def ix4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve4 : Array (Array ℤ) := #[#[9],#[2,3,5,9,5,3,4],#[0,1,2,10,9,1,2,3,11,12,5,3,4],#[288,200,128,72,32,8,0,1,9,17,9,1,2,10,34,74,130,202,290],#[1152,968,800,648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648,800,968,1152]]
def group4 : Market := ⟨10,false,fun i z => ((tariff4[ix4[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve4[j]?.getD #[])[s]?).getD 0⟩
def tariff5 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[7,13,5,0,5,11,13],#[0,2,99,13,68,0,6],#[0,6,11,372,22,14,6],#[0,6,22,356,22,14,6]]
def ix5 : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve5 : Array (Array ℤ) := #[#[19],#[12,6,14,19,14,8,6],#[12,20,28,25,17,12,6,14,22,17,11,6,0],#[294,206,134,78,38,14,6,14,22,30,14,6,0,8,32,72,128,200,288],#[1152,968,800,648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648,800,968,1152]]
def group5 : Market := ⟨10,true,fun i z => ((tariff5[ix5[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve5[j]?.getD #[])[s]?).getD 0⟩
def tariff6 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[192,200,192,168,128,72,0]]
def ix6 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve6 : Array (Array ℤ) := #[#[200],#[8,0,8,32,72,128,200],#[288,200,128,72,32,8,0,8,32,72,128,200,288],#[1152,968,800,648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288],#[1152,968,800,648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648,800,968,1152]]
def group6 : Market := ⟨12,false,fun i z => ((tariff6[ix6[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve6[j]?.getD #[])[s]?).getD 0⟩
def tariff7 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,88,160,216,256,280,288]]
def ix7 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve7 : Array (Array ℤ) := #[#[288],#[288,200,128,72,32,8,0],#[1152,968,800,648,512,392,288,200,128,72,32,8,0],#[1152,968,800,648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288],#[1152,968,800,648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648,800,968,1152]]
def group7 : Market := ⟨12,true,fun i z => ((tariff7[ix7[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve7[j]?.getD #[])[s]?).getD 0⟩
def tariff8 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,1,14,5,12,1,8],#[10,1,14,15,12,0,7],#[3,10,29,14,28,9,0]]
def ix8 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0]
def reserve8 : Array (Array ℤ) := #[#[15],#[15,14,1,10,3,15,18],#[216,96,24,0,9,28,14,29,10,3,27,99,219],#[1944,1536,1176,864,600,384,216,96,24,0,24,96,216,384,600,864,1176,1536,1944]]
def group8 : Market := ⟨13,false,fun i z => ((tariff8[ix8[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve8[j]?.getD #[])[s]?).getD 0⟩
def tariff9 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[3,0,7,5,7,1,209],#[3,0,13,5,7,1,4],#[0,3,4,7,28,4,1]]
def ix9 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0]
def reserve9 : Array (Array ℤ) := #[#[8],#[6,8,1,4,1,7,4],#[217,97,25,1,4,28,7,4,3,0,24,96,216],#[1944,1536,1176,864,600,384,216,96,24,0,24,96,216,384,600,864,1176,1536,1944]]
def group9 : Market := ⟨13,true,fun i z => ((tariff9[ix9[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve9[j]?.getD #[])[s]?).getD 0⟩
def tariff10 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[2,60,96,108,96,85,0],#[2,60,96,108,96,60,0],#[2,60,96,469,96,60,0]]
def ix10 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
def reserve10 : Array (Array ℤ) := #[#[110],#[108,50,14,2,14,50,110],#[108,48,12,0,12,48,108,50,14,2,14,50,110],#[972,768,588,432,300,192,108,48,12,0,12,48,108,192,300,432,588,768,972]]
def group10 : Market := ⟨14,false,fun i z => ((tariff10[ix10[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve10[j]?.getD #[])[s]?).getD 0⟩
def tariff11 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,59,95,107,95,59,5],#[0,59,95,155,95,59,5]]
def ix11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
def reserve11 : Array (Array ℤ) := #[#[112],#[112,53,17,5,17,53,107],#[113,53,17,5,17,53,107,48,12,0,12,48,108],#[972,768,588,432,300,192,108,48,12,0,12,48,108,192,300,432,588,768,972]]
def group11 : Market := ⟨14,true,fun i z => ((tariff11[ix11[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve11[j]?.getD #[])[s]?).getD 0⟩
def tariff12 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[2,50,94,122,94,48,0],#[2,50,94,457,306,46,0],#[2,46,94,110,94,48,0]]
def ix12 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve12 : Array (Array ℤ) := #[#[112],#[110,62,18,2,18,64,112],#[144,64,16,0,16,64,110,62,18,2,18,66,146],#[1296,1024,784,576,400,256,144,64,16,0,16,64,144,256,400,576,784,1024,1296]]
def group12 : Market := ⟨15,false,fun i z => ((tariff12[ix12[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve12[j]?.getD #[])[s]?).getD 0⟩
def tariff13 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,46,94,123,95,126,7],#[0,46,319,110,95,86,7],#[0,48,94,110,153,46,9]]
def ix13 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve13 : Array (Array ℤ) := #[#[117],#[117,71,23,7,23,62,110],#[153,73,25,9,25,62,110,64,16,0,16,64,144],#[1296,1024,784,576,400,256,144,64,16,0,16,64,144,256,400,576,784,1024,1296]]
def group13 : Market := ⟨15,true,fun i z => ((tariff13[ix13[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve13[j]?.getD #[])[s]?).getD 0⟩
def tariff14 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,162,128,144,128,121,105],#[0,162,128,144,128,162,105]]
def ix14 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve14 : Array (Array ℤ) := #[#[249],#[249,169,121,105,121,128,144],#[1296,1024,784,576,400,256,144,64,16,0,16,64,144],#[1296,1024,784,576,400,256,144,64,16,0,16,64,144,256,400,576,784,1024,1296]]
def group14 : Market := ⟨16,false,fun i z => ((tariff14[ix14[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve14[j]?.getD #[])[s]?).getD 0⟩
def tariff15 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,80,128,144,128,144,128],#[0,157,128,163,128,172,128]]
def ix15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve15 : Array (Array ℤ) := #[#[272],#[272,192,144,128,144,128,144],#[1296,1024,784,576,400,256,144,64,16,0,16,64,144],#[1296,1024,784,576,400,256,144,64,16,0,16,64,144,256,400,576,784,1024,1296]]
def group15 : Market := ⟨16,true,fun i z => ((tariff15[ix15[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve15[j]?.getD #[])[s]?).getD 0⟩
def tariff16 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[41,52,20,0,20,52,84],#[0,32,64,83,63,31,43]]
def ix16 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve16 : Array (Array ℤ) := #[#[83],#[43,31,63,83,64,32,0],#[1152,800,512,288,128,32,0,32,128,288,512,800,1152]]
def group16 : Market := ⟨17,false,fun i z => ((tariff16[ix16[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve16[j]?.getD #[])[s]?).getD 0⟩
def tariff17 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[34,51,19,0,19,51,299],#[0,32,64,84,64,33,49]]
def ix17 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve17 : Array (Array ℤ) := #[#[83],#[49,33,64,84,64,32,0],#[1152,800,512,288,128,32,0,32,128,288,512,800,1152]]
def group17 : Market := ⟨17,true,fun i z => ((tariff17[ix17[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve17[j]?.getD #[])[s]?).getD 0⟩
def tariff18 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[432,420,384,324,240,132,0]]
def ix18 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve18 : Array (Array ℤ) := #[#[432],#[0,12,48,108,192,300,432],#[432,300,192,108,48,12,0,12,48,108,192,300,432]]
def group18 : Market := ⟨18,false,fun i z => ((tariff18[ix18[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve18[j]?.getD #[])[s]?).getD 0⟩
def tariff19 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,132,240,324,384,420,432]]
def ix19 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve19 : Array (Array ℤ) := #[#[432],#[432,300,192,108,48,12,0],#[432,300,192,108,48,12,0,12,48,108,192,300,432]]
def group19 : Market := ⟨18,true,fun i z => ((tariff19[ix19[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve19[j]?.getD #[])[s]?).getD 0⟩
def tariff20 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[37,24,11,0,11,24,60],#[0,36,48,60,48,35,23]]
def ix20 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve20 : Array (Array ℤ) := #[#[59],#[23,35,48,60,48,36,0],#[1296,900,576,324,144,36,0,36,144,324,576,900,1296]]
def group20 : Market := ⟨19,false,fun i z => ((tariff20[ix20[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve20[j]?.getD #[])[s]?).getD 0⟩
def tariff21 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[31,24,11,0,11,24,232],#[0,36,49,60,49,37,29]]
def ix21 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve21 : Array (Array ℤ) := #[#[60],#[29,37,49,60,49,36,0],#[1296,900,576,324,144,36,0,36,144,324,576,900,1296]]
def group21 : Market := ⟨19,true,fun i z => ((tariff21[ix21[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve21[j]?.getD #[])[s]?).getD 0⟩
def tariff22 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[77,62,46,0,139,64,79],#[0,15,63,347,63,17,2]]
def ix22 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve22 : Array (Array ℤ) := #[#[79],#[2,17,33,79,31,15,0],#[576,400,256,144,64,16,0,16,64,144,256,400,576]]
def group22 : Market := ⟨20,false,fun i z => ((tariff22[ix22[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve22[j]?.getD #[])[s]?).getD 0⟩
def tariff23 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[32,16,0,16,32,16,32],#[0,16,0,16,32,16,0]]
def ix23 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve23 : Array (Array ℤ) := #[#[32],#[0,16,32,16,0,16,0],#[576,400,256,144,64,16,0,16,64,144,256,400,576]]
def group23 : Market := ⟨20,true,fun i z => ((tariff23[ix23[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve23[j]?.getD #[])[s]?).getD 0⟩
def tariff24 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[124,100,72,0,72,98,122],#[2,28,100,124,100,28,0]]
def ix24 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve24 : Array (Array ℤ) := #[#[124],#[0,24,52,124,52,26,2],#[864,600,384,216,96,24,0,24,96,216,384,600,864]]
def group24 : Market := ⟨21,false,fun i z => ((tariff24[ix24[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve24[j]?.getD #[])[s]?).getD 0⟩
def tariff25 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[120,96,24,0,38,93,117],#[3,58,96,503,96,113,0]]
def ix25 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve25 : Array (Array ℤ) := #[#[120],#[0,24,96,120,82,27,3],#[864,600,384,216,96,24,0,24,96,216,384,600,864]]
def group25 : Market := ⟨21,true,fun i z => ((tariff25[ix25[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve25[j]?.getD #[])[s]?).getD 0⟩
def tariff26 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[57,37,0,10,1,37,57],#[0,36,56,47,57,37,0]]
def ix26 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve26 : Array (Array ℤ) := #[#[57],#[0,20,57,47,56,20,0],#[720,500,320,180,80,20,0,20,80,180,320,500,720]]
def group26 : Market := ⟨22,false,fun i z => ((tariff26[ix26[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve26[j]?.getD #[])[s]?).getD 0⟩
def tariff27 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[40,20,0,8,0,63,61],#[0,41,61,52,61,41,21]]
def ix27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve27 : Array (Array ℤ) := #[#[60],#[21,41,61,52,61,20,0],#[720,500,320,180,80,20,0,20,80,180,320,500,720]]
def group27 : Market := ⟨22,true,fun i z => ((tariff27[ix27[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve27[j]?.getD #[])[s]?).getD 0⟩
def tariff28 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[89,45,1,5,0,44,88],#[1,45,105,84,88,44,0]]
def ix28 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve28 : Array (Array ℤ) := #[#[89],#[0,44,88,84,89,45,1],#[1584,1100,704,396,176,44,0,44,176,396,704,1100,1584]]
def group28 : Market := ⟨23,false,fun i z => ((tariff28[ix28[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve28[j]?.getD #[])[s]?).getD 0⟩
def tariff29 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[82,43,0,4,0,44,88],#[0,44,88,84,104,45,6]]
def ix29 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve29 : Array (Array ℤ) := #[#[88],#[6,45,89,84,88,44,0],#[1584,1100,704,396,176,44,0,44,176,396,704,1100,1584]]
def group29 : Market := ⟨23,true,fun i z => ((tariff29[ix29[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve29[j]?.getD #[])[s]?).getD 0⟩
def tariff30 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0]]
def ix30 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve30 : Array (Array ℤ) := #[#[16],#[576,400,256,144,64,16,0],#[576,400,256,144,64,16,0,16,64,144,256,400,576]]
def group30 : Market := ⟨24,false,fun i z => ((tariff30[ix30[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve30[j]?.getD #[])[s]?).getD 0⟩
def bookData : Array (Option Market) := #[none,none,none,none,none,none,none,none,none,none,none,none,some group0,some group1,none,none,none,some group2,none,some group3,some group4,some group5,none,none,some group6,some group7,some group8,some group9,some group10,some group11,some group12,some group13,some group14,some group15,some group16,some group17,some group18,some group19,some group20,some group21,some group22,some group23,some group24,some group25,some group26,some group27,some group28,some group29,some group30,none]
def book : Book := fun d a => (bookData[2*d+(if a then 1 else 0)]?).join
def row : Cell → ℤ := fun i => (#[0,96,128,270,160,657,210,615,435,687,192,1930,166,931,1090,1325,181,2358,185,1653,1307,891,275,5226,160,404,435,1411,0,2528,0,1325,606,446,715,7308,0,475,544,2231,0,2808,0,1391,1764,620,0,8100,210] : Array ℤ)[i.val]?.getD 0
def col : Cell → ℤ := fun i => (#[0,2735,1826,1573,1827,2741,4581,2735,1341,700,520,700,1342,2748,1825,700,196,98,196,701,1831,1580,520,98,0,98,520,1578,1825,700,196,98,196,700,1831,2736,1341,700,520,700,1341,0,0,2734,1826,1572,1826,2732,4585] : Array ℤ)[i.val]?.getD 0
def payAt (j : ℕ) : Bool := safeEntry 2 avail (j/2) (decide (j%2=1)) (book (j/2) (decide (j%2=1)))
def earns (i : Cell) := (avail i).all (fun s => decide ((2:ℤ)*value W i.val*r s.val+totalRent book i s ≤ row i+col s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem covers : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s => !(originalRules 2).all (fun v => permits v i s) || decide (s ∈ avail i)))=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment0 : ((List.range 4).map (fun h => h+2)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance0 : ((List.finRange 49).filter (fun i => i.val/7=0)).all earns=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment1 : ((List.range 4).map (fun h => h+6)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance1 : ((List.finRange 49).filter (fun i => i.val/7=1)).all earns=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment2 : ((List.range 4).map (fun h => h+10)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance2 : ((List.finRange 49).filter (fun i => i.val/7=2)).all earns=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment3 : ((List.range 4).map (fun h => h+14)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance3 : ((List.finRange 49).filter (fun i => i.val/7=3)).all earns=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment4 : ((List.range 4).map (fun h => h+18)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance4 : ((List.finRange 49).filter (fun i => i.val/7=4)).all earns=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment5 : ((List.range 4).map (fun h => h+22)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance5 : ((List.finRange 49).filter (fun i => i.val/7=5)).all earns=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment6 : ((List.range 4).map (fun h => h+26)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance6 : ((List.finRange 49).filter (fun i => i.val/7=6)).all earns=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment7 : ((List.range 4).map (fun h => h+30)).all payAt=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment8 : ((List.range 4).map (fun h => h+34)).all payAt=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment9 : ((List.range 4).map (fun h => h+38)).all payAt=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment10 : ((List.range 4).map (fun h => h+42)).all payAt=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment11 : ((List.range 4).map (fun h => h+46)).all payAt=true := by decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell2
theorem closes (q : Equiv.Perm Cell) (ok : ∀v∈originalRules 2,livesIn q v) : trueScore q ≤ 57184 := by
  apply trueBoardUpper 2 avail book row col 57184 _ _ _ (by decide) q (directSeatAdmission 2 avail covers q ok)
  · intro d hd a
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    let j := 2*d+(if a then 1 else 0)
    have bounds : 2 ≤ j ∧ j<50 := by cases a <;> simp only [j,Bool.false_eq_true,if_false,if_true] <;> omega
    have actual : payAt j=true := by
      by_cases b0 : j<6
      · apply List.all_eq_true.mp payment0 j
        exact List.mem_map.mpr ⟨j-2,List.mem_range.mpr (by omega),by omega⟩
      by_cases b1 : j<10
      · apply List.all_eq_true.mp payment1 j
        exact List.mem_map.mpr ⟨j-6,List.mem_range.mpr (by omega),by omega⟩
      by_cases b2 : j<14
      · apply List.all_eq_true.mp payment2 j
        exact List.mem_map.mpr ⟨j-10,List.mem_range.mpr (by omega),by omega⟩
      by_cases b3 : j<18
      · apply List.all_eq_true.mp payment3 j
        exact List.mem_map.mpr ⟨j-14,List.mem_range.mpr (by omega),by omega⟩
      by_cases b4 : j<22
      · apply List.all_eq_true.mp payment4 j
        exact List.mem_map.mpr ⟨j-18,List.mem_range.mpr (by omega),by omega⟩
      by_cases b5 : j<26
      · apply List.all_eq_true.mp payment5 j
        exact List.mem_map.mpr ⟨j-22,List.mem_range.mpr (by omega),by omega⟩
      by_cases b6 : j<30
      · apply List.all_eq_true.mp payment6 j
        exact List.mem_map.mpr ⟨j-26,List.mem_range.mpr (by omega),by omega⟩
      by_cases b7 : j<34
      · apply List.all_eq_true.mp payment7 j
        exact List.mem_map.mpr ⟨j-30,List.mem_range.mpr (by omega),by omega⟩
      by_cases b8 : j<38
      · apply List.all_eq_true.mp payment8 j
        exact List.mem_map.mpr ⟨j-34,List.mem_range.mpr (by omega),by omega⟩
      by_cases b9 : j<42
      · apply List.all_eq_true.mp payment9 j
        exact List.mem_map.mpr ⟨j-38,List.mem_range.mpr (by omega),by omega⟩
      by_cases b10 : j<46
      · apply List.all_eq_true.mp payment10 j
        exact List.mem_map.mpr ⟨j-42,List.mem_range.mpr (by omega),by omega⟩
      have b11 : j<50 := bounds.2
      apply List.all_eq_true.mp payment11 j
      exact List.mem_map.mpr ⟨j-46,List.mem_range.mpr (by omega),by omega⟩
    have oddIndex : (2*d+1)/2=d := by omega
    cases a <;> simpa [payAt,j,oddIndex] using actual
  · intro i s hs
    have b : i.val/7 < 7 := by have := i.isLt; omega
    have e : earns i=true := by
      interval_cases h : i.val/7
      · exact List.all_eq_true.mp balance0 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance1 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance2 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance3 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance4 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance5 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance6 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · decide +kernel
end BoardCell2
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
def menus : Array (List Cell) := #[[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47],[41],[48],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47],[0]]
def avail : Seats := fun i => (menus[(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,4,0] : Array ℕ)[i.val]?.getD 0]?).getD []
def tariff0 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[96,100,96,84,64,36,0]]
def ix0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve0 : Array (Array ℤ) := #[#[100],#[4,0,4,16,36,64,100],#[144,100,64,36,16,4,0,4,16,36,64,100,144],#[576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144],#[576,484,400,324,256,196,144,100,64,36,16,4,0,4,16,36,64,100,144,196,256,324,400,484,576]]
def group0 : Market := ⟨12,false,fun i z => ((tariff0[ix0[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve0[j]?.getD #[])[s]?).getD 0⟩
def tariff1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,18,29,35,29,18,0],#[3,18,32,38,32,18,0],#[3,14,32,38,130,14,0]]
def ix1 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
def reserve1 : Array (Array ℤ) := #[#[38],#[38,20,9,3,9,23,38],#[54,24,6,0,6,20,38,20,9,3,9,27,57],#[486,384,294,216,150,96,54,24,6,0,6,24,54,96,150,216,294,384,486]]
def group1 : Market := ⟨14,false,fun i z => ((tariff1[ix1[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve1[j]?.getD #[])[s]?).getD 0⟩
def tariff2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,16,32,35,29,18,1],#[0,17,32,35,29,12,1],#[0,12,30,36,30,18,1]]
def ix2 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
def reserve2 : Array (Array ℤ) := #[#[35],#[36,19,7,1,7,18,35],#[55,25,7,1,7,24,36,18,6,0,6,24,54],#[486,384,294,216,150,96,54,24,6,0,6,24,54,96,150,216,294,384,486]]
def group2 : Market := ⟨14,true,fun i z => ((tariff2[ix2[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve2[j]?.getD #[])[s]?).getD 0⟩
def tariff3 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,40,64,77,64,40,0],#[0,40,184,72,64,52,0],#[0,40,92,72,64,40,0]]
def ix3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve3 : Array (Array ℤ) := #[#[72],#[72,32,8,0,8,32,72],#[72,32,8,0,8,32,72,32,8,0,8,32,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648]]
def group3 : Market := ⟨15,false,fun i z => ((tariff3[ix3[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve3[j]?.getD #[])[s]?).getD 0⟩
def tariff4 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,40,67,78,64,61,1],#[0,40,67,78,176,43,1],#[0,40,64,72,64,40,1]]
def ix4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve4 : Array (Array ℤ) := #[#[73],#[73,33,9,1,9,33,72],#[73,33,9,1,9,33,72,32,8,0,8,32,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648]]
def group4 : Market := ⟨15,true,fun i z => ((tariff4[ix4[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve4[j]?.getD #[])[s]?).getD 0⟩
def tariff5 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,40,64,72,64,72,64],#[0,40,64,79,64,72,64]]
def ix5 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve5 : Array (Array ℤ) := #[#[136],#[136,96,72,64,72,64,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72],#[648,512,392,288,200,128,72,32,8,0,8,32,72,128,200,288,392,512,648]]
def group5 : Market := ⟨16,false,fun i z => ((tariff5[ix5[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve5[j]?.getD #[])[s]?).getD 0⟩
def tariff6 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[13,19,10,0,10,19,35],#[0,16,26,35,26,16,22]]
def ix6 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve6 : Array (Array ℤ) := #[#[35],#[22,16,26,35,26,16,0],#[576,400,256,144,64,16,0,16,64,144,256,400,576]]
def group6 : Market := ⟨17,false,fun i z => ((tariff6[ix6[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve6[j]?.getD #[])[s]?).getD 0⟩
def tariff7 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[11,19,9,0,9,19,142],#[0,16,26,35,26,16,24]]
def ix7 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve7 : Array (Array ℤ) := #[#[35],#[24,16,26,35,26,16,0],#[576,400,256,144,64,16,0,16,64,144,256,400,576]]
def group7 : Market := ⟨17,true,fun i z => ((tariff7[ix7[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve7[j]?.getD #[])[s]?).getD 0⟩
def tariff8 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[216,210,192,162,120,66,0]]
def ix8 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve8 : Array (Array ℤ) := #[#[216],#[0,6,24,54,96,150,216],#[216,150,96,54,24,6,0,6,24,54,96,150,216]]
def group8 : Market := ⟨18,false,fun i z => ((tariff8[ix8[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve8[j]?.getD #[])[s]?).getD 0⟩
def tariff9 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[216,210,192,162,120,66,0]]
def ix9 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve9 : Array (Array ℤ) := #[#[216],#[0,6,24,54,96,150,216],#[216,150,96,54,24,6,0,6,24,54,96,150,216]]
def group9 : Market := ⟨18,true,fun i z => ((tariff9[ix9[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve9[j]?.getD #[])[s]?).getD 0⟩
def tariff10 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[19,13,6,0,6,13,114],#[0,18,25,31,25,18,12]]
def ix10 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve10 : Array (Array ℤ) := #[#[31],#[12,18,25,31,25,18,0],#[648,450,288,162,72,18,0,18,72,162,288,450,648]]
def group10 : Market := ⟨19,false,fun i z => ((tariff10[ix10[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve10[j]?.getD #[])[s]?).getD 0⟩
def tariff11 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[17,13,6,0,6,13,116],#[0,18,25,31,25,18,14]]
def ix11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve11 : Array (Array ℤ) := #[#[31],#[14,18,25,31,25,18,0],#[648,450,288,162,72,18,0,18,72,162,288,450,648]]
def group11 : Market := ⟨19,true,fun i z => ((tariff11[ix11[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve11[j]?.getD #[])[s]?).getD 0⟩
def tariff12 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[9,1,37,71,8,0,8],#[1,13,1,162,108,11,0]]
def ix12 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve12 : Array (Array ℤ) := #[#[9],#[0,8,19,9,1,9,1],#[288,200,128,72,32,8,0,8,32,72,128,200,288]]
def group12 : Market := ⟨20,false,fun i z => ((tariff12[ix12[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve12[j]?.getD #[])[s]?).getD 0⟩
def tariff13 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[40,32,24,0,24,32,40],#[0,8,118,172,32,8,0]]
def ix13 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve13 : Array (Array ℤ) := #[#[40],#[0,8,16,40,16,8,0],#[288,200,128,72,32,8,0,8,32,72,128,200,288]]
def group13 : Market := ⟨20,true,fun i z => ((tariff13[ix13[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve13[j]?.getD #[])[s]?).getD 0⟩
def tariff14 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[38,48,36,0,35,47,38],#[10,1,36,48,36,0,10]]
def ix14 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve14 : Array (Array ℤ) := #[#[48],#[10,0,12,48,13,1,10],#[432,300,192,108,48,12,0,12,48,108,192,300,432]]
def group14 : Market := ⟨21,false,fun i z => ((tariff14[ix14[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve14[j]?.getD #[])[s]?).getD 0⟩
def tariff15 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[15,27,15,0,12,24,16],#[11,3,15,213,15,0,12]]
def ix15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
def reserve15 : Array (Array ℤ) := #[#[27],#[12,0,12,27,15,3,11],#[432,300,192,108,48,12,0,12,48,108,192,300,432]]
def group15 : Market := ⟨21,true,fun i z => ((tariff15[ix15[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve15[j]?.getD #[])[s]?).getD 0⟩
def tariff16 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[13,20,10,0,10,22,13],#[7,0,10,45,10,0,7]]
def ix16 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve16 : Array (Array ℤ) := #[#[20],#[7,0,10,20,10,0,7],#[360,250,160,90,40,10,0,10,40,90,160,250,360]]
def group16 : Market := ⟨22,false,fun i z => ((tariff16[ix16[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve16[j]?.getD #[])[s]?).getD 0⟩
def tariff17 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[10,20,10,0,7,19,12],#[8,2,12,20,10,0,10]]
def ix17 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve17 : Array (Array ℤ) := #[#[19],#[10,0,10,20,12,2,8],#[360,250,160,90,40,10,0,10,40,90,160,250,360]]
def group17 : Market := ⟨22,true,fun i z => ((tariff17[ix17[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve17[j]?.getD #[])[s]?).getD 0⟩
def tariff18 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[43,22,0,3,0,22,84],#[0,22,44,41,44,22,1]]
def ix18 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve18 : Array (Array ℤ) := #[#[44],#[1,22,44,41,44,22,0],#[792,550,352,198,88,22,0,22,88,198,352,550,792]]
def group18 : Market := ⟨23,false,fun i z => ((tariff18[ix18[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve18[j]?.getD #[])[s]?).getD 0⟩
def tariff19 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[41,23,1,3,0,22,86],#[0,22,53,41,43,21,3]]
def ix19 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve19 : Array (Array ℤ) := #[#[44],#[3,21,43,41,44,22,0],#[792,550,352,198,88,22,0,22,88,198,352,550,792]]
def group19 : Market := ⟨23,true,fun i z => ((tariff19[ix19[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve19[j]?.getD #[])[s]?).getD 0⟩
def tariff20 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0]]
def ix20 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve20 : Array (Array ℤ) := #[#[8],#[288,200,128,72,32,8,0],#[288,200,128,72,32,8,0,8,32,72,128,200,288]]
def group20 : Market := ⟨24,false,fun i z => ((tariff20[ix20[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve20[j]?.getD #[])[s]?).getD 0⟩
def bookData : Array (Option Market) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some group0,none,none,none,some group1,some group2,some group3,some group4,some group5,none,some group6,some group7,some group8,some group9,some group10,some group11,some group12,some group13,some group14,some group15,some group16,some group17,some group18,some group19,some group20,none]
def book : Book := fun d a => (bookData[2*d+(if a then 1 else 0)]?).join
def row : Cell → ℤ := fun i => (#[0,48,64,136,80,303,106,303,219,340,96,827,80,449,564,604,85,1179,95,821,611,441,139,2613,80,203,219,695,0,1349,0,604,303,218,360,3654,0,239,267,1205,0,1331,0,685,899,311,0,4050,106] : Array ℤ)[i.val]?.getD 0
def col : Cell → ℤ := fun i => (#[0,1366,913,786,910,1365,2198,1366,669,349,260,349,669,1366,910,349,98,49,98,349,911,786,260,49,0,49,260,787,910,349,98,49,98,349,911,1364,669,349,260,349,669,0,2197,1365,913,786,910,1364,0] : Array ℤ)[i.val]?.getD 0
def payAt (j : ℕ) : Bool := safeEntry 1 avail (j/2) (decide (j%2=1)) (book (j/2) (decide (j%2=1)))
def earns (i : Cell) := (avail i).all (fun s => decide ((1:ℤ)*value W i.val*r s.val+totalRent book i s ≤ row i+col s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem covers : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s => !(originalRules 3).all (fun v => permits v i s) || decide (s ∈ avail i)))=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment0 : ((List.range 4).map (fun h => h+2)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance0 : ((List.finRange 49).filter (fun i => i.val/7=0)).all earns=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment1 : ((List.range 4).map (fun h => h+6)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance1 : ((List.finRange 49).filter (fun i => i.val/7=1)).all earns=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment2 : ((List.range 4).map (fun h => h+10)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance2 : ((List.finRange 49).filter (fun i => i.val/7=2)).all earns=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment3 : ((List.range 4).map (fun h => h+14)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance3 : ((List.finRange 49).filter (fun i => i.val/7=3)).all earns=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment4 : ((List.range 4).map (fun h => h+18)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance4 : ((List.finRange 49).filter (fun i => i.val/7=4)).all earns=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment5 : ((List.range 4).map (fun h => h+22)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance5 : ((List.finRange 49).filter (fun i => i.val/7=5)).all earns=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment6 : ((List.range 4).map (fun h => h+26)).all payAt=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance6 : ((List.finRange 49).filter (fun i => i.val/7=6)).all earns=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment7 : ((List.range 4).map (fun h => h+30)).all payAt=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment8 : ((List.range 4).map (fun h => h+34)).all payAt=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment9 : ((List.range 4).map (fun h => h+38)).all payAt=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment10 : ((List.range 4).map (fun h => h+42)).all payAt=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem payment11 : ((List.range 4).map (fun h => h+46)).all payAt=true := by decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell3
theorem closes (q : Equiv.Perm Cell) (ok : ∀v∈originalRules 3,livesIn q v) : trueScore q ≤ 57184 := by
  apply trueBoardUpper 1 avail book row col 57184 _ _ _ (by decide) q (directSeatAdmission 3 avail covers q ok)
  · intro d hd a
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    let j := 2*d+(if a then 1 else 0)
    have bounds : 2 ≤ j ∧ j<50 := by cases a <;> simp only [j,Bool.false_eq_true,if_false,if_true] <;> omega
    have actual : payAt j=true := by
      by_cases b0 : j<6
      · apply List.all_eq_true.mp payment0 j
        exact List.mem_map.mpr ⟨j-2,List.mem_range.mpr (by omega),by omega⟩
      by_cases b1 : j<10
      · apply List.all_eq_true.mp payment1 j
        exact List.mem_map.mpr ⟨j-6,List.mem_range.mpr (by omega),by omega⟩
      by_cases b2 : j<14
      · apply List.all_eq_true.mp payment2 j
        exact List.mem_map.mpr ⟨j-10,List.mem_range.mpr (by omega),by omega⟩
      by_cases b3 : j<18
      · apply List.all_eq_true.mp payment3 j
        exact List.mem_map.mpr ⟨j-14,List.mem_range.mpr (by omega),by omega⟩
      by_cases b4 : j<22
      · apply List.all_eq_true.mp payment4 j
        exact List.mem_map.mpr ⟨j-18,List.mem_range.mpr (by omega),by omega⟩
      by_cases b5 : j<26
      · apply List.all_eq_true.mp payment5 j
        exact List.mem_map.mpr ⟨j-22,List.mem_range.mpr (by omega),by omega⟩
      by_cases b6 : j<30
      · apply List.all_eq_true.mp payment6 j
        exact List.mem_map.mpr ⟨j-26,List.mem_range.mpr (by omega),by omega⟩
      by_cases b7 : j<34
      · apply List.all_eq_true.mp payment7 j
        exact List.mem_map.mpr ⟨j-30,List.mem_range.mpr (by omega),by omega⟩
      by_cases b8 : j<38
      · apply List.all_eq_true.mp payment8 j
        exact List.mem_map.mpr ⟨j-34,List.mem_range.mpr (by omega),by omega⟩
      by_cases b9 : j<42
      · apply List.all_eq_true.mp payment9 j
        exact List.mem_map.mpr ⟨j-38,List.mem_range.mpr (by omega),by omega⟩
      by_cases b10 : j<46
      · apply List.all_eq_true.mp payment10 j
        exact List.mem_map.mpr ⟨j-42,List.mem_range.mpr (by omega),by omega⟩
      have b11 : j<50 := bounds.2
      apply List.all_eq_true.mp payment11 j
      exact List.mem_map.mpr ⟨j-46,List.mem_range.mpr (by omega),by omega⟩
    have oddIndex : (2*d+1)/2=d := by omega
    cases a <;> simpa [payAt,j,oddIndex] using actual
  · intro i s hs
    have b : i.val/7 < 7 := by have := i.isLt; omega
    have e : earns i=true := by
      interval_cases h : i.val/7
      · exact List.all_eq_true.mp balance0 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance1 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance2 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance3 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance4 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance5 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance6 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · decide +kernel
end BoardCell3
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell4
def menus : Array (List Cell) := #[[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47],[41],[48],[6],[0]]
def avail : Seats := fun i => (menus[(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,4,0] : Array ℕ)[i.val]?.getD 0]?).getD []
def tariff0 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,20,41,61,81,102,122],#[0,20,41,61,81,705,122],#[0,20,493,61,81,102,122],#[0,20,41,2391,81,102,122],#[0,20,84,61,81,102,122]]
def ix0 : Array ℕ := #[0,0,0,0,1,0,0,0,0,1,0,0,0,0,2,0,0,0,0,3,0,0,0,0,1,0,0,0,0,4,0,0,0,0,1,0,0,0,0,1,0,0,0,0,5,0,0,0,0]
def reserve0 : Array (Array ℤ) := #[#[546],#[547,526,506,486,465,445,425],#[547,527,506,486,466,445,425,405,384,364,344,323,303],#[548,527,507,486,466,446,425,405,385,364,344,324,303,283,263,242,222,202,181],#[549,528,508,487,467,446,426,405,385,365,344,324,304,283,263,243,222,202,182,161,141,121,100,80,60],#[1064,744,552,488,468,447,427,406,386,365,345,324,304,284,263,243,223,202,182,162,141,121,101,80,60,40,20,0,64,256,576],#[5550,4462,3502,2670,1966,1390,942,622,430,366,346,325,305,284,264,243,223,203,182,162,142,121,101,81,60,40,20,0,64,256,576,1024,1600,2304,3136,4096,5184],#[14644,12788,11060,9460,7988,6644,5428,4340,3380,2548,1844,1268,820,500,308,244,224,203,183,162,142,122,101,81,61,40,20,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216,10816,12544,14400],#[28346,25722,23226,20858,18618,16506,14522,12666,10938,9338,7866,6522,5306,4218,3258,2426,1722,1146,698,378,186,122,102,81,61,84,20,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216,10816,12544,14400,16384,18496,20736,23104,25600,28224],#[46656,43264,40000,36864,33856,30976,28224,25600,23104,20736,18496,16384,14400,12544,10816,9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216,10816,12544,14400,16384,18496,20736,23104,25600,28224,30976,33856,36864,40000,43264,46656]]
def group0 : Market := ⟨5,false,fun i z => ((tariff0[ix0[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve0[j]?.getD #[])[s]?).getD 0⟩
def tariff1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[122,102,81,61,41,20,0],#[122,161,81,61,41,20,0],#[122,102,125,61,41,20,0]]
def ix1 : Array ℕ := #[0,0,0,0,1,0,0,0,0,1,0,0,0,0,2,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,3,0,0,0,0]
def reserve1 : Array (Array ℤ) := #[#[546],#[425,445,465,486,506,526,547],#[303,323,344,364,384,405,425,445,466,486,506,527,547],#[181,202,222,242,263,283,303,324,344,364,385,405,425,446,466,487,507,527,548],#[60,80,100,121,141,161,182,202,222,243,263,283,304,324,344,365,385,406,426,446,467,487,508,528,549],#[576,256,64,0,20,40,60,80,101,121,141,162,182,202,223,243,263,284,304,325,345,365,386,406,427,447,468,488,552,744,1064],#[5184,4096,3136,2304,1600,1024,576,256,64,0,20,40,60,81,101,121,142,162,182,203,223,244,264,284,305,325,346,366,430,622,942,1390,1966,2670,3502,4462,5550],#[14400,12544,10816,9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,20,40,61,81,101,122,142,163,183,203,224,244,308,500,820,1268,1844,2548,3380,4340,5428,6644,7988,9460,11060,12788,14644],#[28224,25600,23104,20736,18496,16384,14400,12544,10816,9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,20,41,61,125,102,122,186,378,698,1146,1722,2426,3258,4218,5306,6522,7866,9338,10938,12666,14522,16506,18618,20858,23226,25722,28346],#[46656,43264,40000,36864,33856,30976,28224,25600,23104,20736,18496,16384,14400,12544,10816,9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216,10816,12544,14400,16384,18496,20736,23104,25600,28224,30976,33856,36864,40000,43264,46656]]
def group1 : Market := ⟨5,true,fun i z => ((tariff1[ix1[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve1[j]?.getD #[])[s]?).getD 0⟩
def tariff2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,224,384,480,576,626,676],#[0,50,146,548,644,694,744],#[0,50,445,528,611,661,1043],#[0,224,384,516,612,644,676]]
def ix2 : Array ℕ := #[0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve2 : Array (Array ℤ) := #[#[1384],#[1384,1160,1000,904,808,758,708],#[1465,1369,1238,1014,854,758,708,676,562,338,178,82,32],#[2244,1828,1476,1188,964,804,708,676,644,512,288,128,32,0,32,128,288,512,800],#[5284,4548,3876,3268,2724,2244,1828,1476,1188,964,804,708,676,644,512,288,128,32,0,32,128,288,512,800,1152],#[10368,9248,8192,7200,6272,5408,4608,3872,3200,2592,2048,1568,1152,800,512,288,128,32,0,32,128,288,512,800,1152,1568,2048,2592,3200,3872,4608],#[18432,16928,15488,14112,12800,11552,10368,9248,8192,7200,6272,5408,4608,3872,3200,2592,2048,1568,1152,800,512,288,128,32,0,32,128,288,512,800,1152,1568,2048,2592,3200,3872,4608],#[18432,16928,15488,14112,12800,11552,10368,9248,8192,7200,6272,5408,4608,3872,3200,2592,2048,1568,1152,800,512,288,128,32,0,32,128,288,512,800,1152,1568,2048,2592,3200,3872,4608,5408,6272,7200,8192,9248,10368],#[18432,16928,15488,14112,12800,11552,10368,9248,8192,7200,6272,5408,4608,3872,3200,2592,2048,1568,1152,800,512,288,128,32,0,32,128,288,512,800,1152,1568,2048,2592,3200,3872,4608,5408,6272,7200,8192,9248,10368,11552,12800,14112,15488,16928,18432]]
def group2 : Market := ⟨6,false,fun i z => ((tariff2[ix2[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve2[j]?.getD #[])[s]?).getD 0⟩
def tariff3 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[192,160,96,0,39,71,103],#[0,39,323,355,387,1240,1894],#[0,32,454,1563,1617,2090,1681],#[89,185,217,192,160,64,0]]
def ix3 : Array ℕ := #[0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve3 : Array (Array ℤ) := #[#[192],#[0,32,96,192,153,121,89],#[0,32,96,192,153,121,89,121,217,377,601,889,1241],#[0,32,96,192,217,121,89,121,217,377,601,889,1241,1657,2137,2681,3289,3961,4697],#[1152,800,512,288,128,32,0,32,96,192,217,121,89,121,217,377,601,889,1241,1657,2137,2681,3289,3961,4697],#[4608,3872,3200,2592,2048,1568,1152,800,512,288,128,32,0,32,128,288,512,800,1152,1568,2048,2592,3200,3872,4608,5408,6272,7200,8192,9248,10368],#[10368,9248,8192,7200,6272,5408,4608,3872,3200,2592,2048,1568,1152,800,512,288,128,32,0,32,128,288,512,800,1152,1568,2048,2592,3200,3872,4608,5408,6272,7200,8192,9248,10368],#[18432,16928,15488,14112,12800,11552,10368,9248,8192,7200,6272,5408,4608,3872,3200,2592,2048,1568,1152,800,512,288,128,32,0,32,128,288,512,800,1152,1568,2048,2592,3200,3872,4608,5408,6272,7200,8192,9248,10368],#[18432,16928,15488,14112,12800,11552,10368,9248,8192,7200,6272,5408,4608,3872,3200,2592,2048,1568,1152,800,512,288,128,32,0,32,128,288,512,800,1152,1568,2048,2592,3200,3872,4608,5408,6272,7200,8192,9248,10368,11552,12800,14112,15488,16928,18432]]
def group3 : Market := ⟨6,true,fun i z => ((tariff3[ix3[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve3[j]?.getD #[])[s]?).getD 0⟩
def tariff4 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[20,13,6,0,5,13,1222],#[41,366,27,68,14,7,0],#[41,4975,2607,21,14,7,0],#[41,34,27,21,14,7,0],#[41,34,27,21,14,178,0],#[41,34,27,21,26,34,0]]
def ix4 : Array ℕ := #[0,0,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,6]
def reserve4 : Array (Array ℤ) := #[#[81],#[61,68,75,81,88,95,102],#[21,27,34,41,48,54,61,68,75,81,88,95,102],#[864,384,96,0,7,14,21,27,34,41,48,54,61,68,75,81,88,95,102],#[7776,6144,4704,3456,2400,1536,864,384,96,0,34,14,21,27,34,41,48,54,61,68,75,82,178,466,946],#[21600,18816,16224,13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0,34,26,21,27,34,41,137,425,905,1577,2441,3497,4745,6185,7817],#[21600,18816,16224,13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0,34,26,21,27,34,41,137,425,905,1577,2441,3497,4745,6185,7817,9641,11657,13865,16265,18857,21641],#[42336,38400,34656,31104,27744,24576,21600,18816,16224,13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0,96,384,864,1536,2400,3456,4704,6144,7776,9600,11616,13824,16224,18816,21600,24576,27744,31104,34656,38400,42336]]
def group4 : Market := ⟨7,false,fun i z => ((tariff4[ix4[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve4[j]?.getD #[])[s]?).getD 0⟩
def tariff5 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,8,30,24,30,38,46],#[0,8,16,24,30,38,46],#[0,8,293,1573,30,4497,4505],#[0,8,16,442,30,38,46],#[0,8,17,24,30,38,46],#[0,37,30,24,30,38,1154]]
def ix5 : Array ℕ := #[0,0,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,6]
def reserve5 : Array (Array ℤ) := #[#[114],#[114,106,98,90,84,76,68],#[114,106,98,90,84,76,68,60,54,46,38,30,24],#[114,106,98,90,84,76,68,60,54,46,38,30,24,16,8,0,96,384,864],#[1620,948,468,180,84,76,68,60,54,46,38,30,24,17,8,0,96,384,864,1536,2400,3456,4704,6144,7776],#[8930,7298,5858,4610,3494,2438,1574,902,422,134,38,30,24,30,37,0,96,384,864,1536,2400,3456,4704,6144,7776,9600,11616,13824,16224,18816,21600],#[22754,19970,17378,14978,12770,10754,8930,7298,5858,4610,3494,2438,1574,902,422,134,38,30,24,30,37,0,96,384,864,1536,2400,3456,4704,6144,7776,9600,11616,13824,16224,18816,21600],#[42336,38400,34656,31104,27744,24576,21600,18816,16224,13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0,96,384,864,1536,2400,3456,4704,6144,7776,9600,11616,13824,16224,18816,21600,24576,27744,31104,34656,38400,42336]]
def group5 : Market := ⟨7,true,fun i z => ((tariff5[ix5[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve5[j]?.getD #[])[s]?).getD 0⟩
def tariff6 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[181,163,99,82,18,0,223],#[245,227,163,146,82,64,0],#[245,227,210,146,82,64,0]]
def ix6 : Array ℕ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0]
def reserve6 : Array (Array ℤ) := #[#[408],#[227,245,309,326,390,408,472],#[64,0,64,82,146,163,227,245,309,327,390,408,472],#[2304,1600,1024,576,256,64,0,64,82,146,163,227,245,309,327,390,408,472,490],#[9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,82,146,210,227,245,309,501,821,1269,1845,2549],#[20736,18496,16384,14400,12544,10816,9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216],#[20736,18496,16384,14400,12544,10816,9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216,10816,12544,14400,16384,18496,20736]]
def group6 : Market := ⟨8,false,fun i z => ((tariff6[ix6[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve6[j]?.getD #[])[s]?).getD 0⟩
def tariff7 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[230,166,107,38,56,87,0],#[230,248,179,192,128,301,0],#[230,243,179,192,128,319,0],#[230,243,307,2483,128,64,0]]
def ix7 : Array ℕ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve7 : Array (Array ℤ) := #[#[460],#[230,294,358,422,409,473,460],#[0,64,128,192,179,243,230,294,358,422,409,473,460],#[2304,1600,1024,576,256,64,0,64,128,192,179,243,230,294,358,422,409,473,460],#[9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,128,192,307,243,230,294,486,806,1254,1830,2534],#[20736,18496,16384,14400,12544,10816,9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216],#[20736,18496,16384,14400,12544,10816,9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216,10816,12544,14400,16384,18496,20736]]
def group7 : Market := ⟨8,true,fun i z => ((tariff7[ix7[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve7[j]?.getD #[])[s]?).getD 0⟩
def tariff8 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,21,189,138,159,63,83],#[0,96,117,138,159,1429,2193],#[0,21,117,138,159,63,83]]
def ix8 : Array ℕ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve8 : Array (Array ℤ) := #[#[221],#[221,200,104,83,63,159,138],#[221,200,104,83,63,159,138,42,21,0,96,384,864],#[947,467,179,83,63,159,138,117,21,0,96,384,864,1536,2400,3456,4704,6144,7776],#[7859,6227,4787,3539,2483,1619,947,467,179,83,63,159,138,117,21,0,96,384,864,1536,2400,3456,4704,6144,7776],#[21600,18816,16224,13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0,96,384,864,1536,2400,3456,4704,6144,7776,9600,11616,13824,16224,18816,21600]]
def group8 : Market := ⟨9,false,fun i z => ((tariff8[ix8[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve8[j]?.getD #[])[s]?).getD 0⟩
def tariff9 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[144,119,173,148,122,29,0],#[115,90,144,119,93,0,1480],#[144,119,173,148,245,29,0],#[118,172,419,122,93,0,54]]
def ix9 : Array ℕ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0]
def reserve9 : Array (Array ℤ) := #[#[381],#[237,262,208,233,259,352,381],#[122,148,172,118,144,237,266,291,237,262,358,646,1126],#[918,438,150,54,0,93,122,218,172,118,214,502,982,1654,2518,3574,4822,6262,7894],#[7830,6198,4758,3510,2454,1590,918,438,150,54,0,93,122,218,172,118,214,502,982,1654,2518,3574,4822,6262,7894],#[21600,18816,16224,13824,11616,9600,7776,6144,4704,3456,2400,1536,864,384,96,0,96,384,864,1536,2400,3456,4704,6144,7776,9600,11616,13824,16224,18816,21600]]
def group9 : Market := ⟨9,true,fun i z => ((tariff9[ix9[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve9[j]?.getD #[])[s]?).getD 0⟩
def tariff10 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[305,244,148,0,26,194,252],#[437,344,369,305,241,94,0],#[491,343,369,305,1591,148,0],#[407,343,368,304,1706,64,0]]
def ix10 : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve10 : Array (Array ℤ) := #[#[711],#[407,471,565,711,686,750,814],#[0,64,128,276,368,343,407,471,619,711,686,750,814],#[2304,1600,1024,576,256,64,0,64,128,304,368,343,407,471,663,983,1431,2007,2711],#[9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216]]
def group10 : Market := ⟨10,false,fun i z => ((tariff10[ix10[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve10[j]?.getD #[])[s]?).getD 0⟩
def tariff11 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,155,219,155,219,411,487],#[0,76,268,332,1019,332,487],#[0,192,306,448,2077,411,524],#[0,114,306,370,1852,332,524]]
def ix11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve11 : Array (Array ℤ) := #[#[883],#[883,728,664,728,664,472,396],#[920,807,743,807,702,588,396,332,396,370,178,64,0],#[2828,2124,1548,1100,780,588,396,332,396,370,178,64,0,64,256,576,1024,1600,2304],#[9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216]]
def group11 : Market := ⟨10,true,fun i z => ((tariff11[ix11[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve11[j]?.getD #[])[s]?).getD 0⟩
def tariff12 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[42,0,15,56,15,29,84],#[0,55,69,27,69,110,42],#[0,55,83,27,69,86,42],#[0,55,69,646,69,83,42]]
def ix12 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0]
def reserve12 : Array (Array ℤ) := #[#[125],#[84,125,111,69,110,96,42],#[84,125,111,69,110,96,42,83,69,27,69,55,0],#[5802,4042,2602,1482,682,202,42,83,69,229,69,55,0,160,640,1440,2560,4000,5760],#[23040,19360,16000,12960,10240,7840,5760,4000,2560,1440,640,160,0,160,640,1440,2560,4000,5760,7840,10240,12960,16000,19360,23040]]
def group12 : Market := ⟨11,false,fun i z => ((tariff12[ix12[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve12[j]?.getD #[])[s]?).getD 0⟩
def tariff13 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[144,89,75,66,65,10,0],#[144,134,79,79,70,55,0],#[144,134,148,79,108,55,0],#[103,102,93,79,122,14,0]]
def ix13 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0]
def reserve13 : Array (Array ℤ) := #[#[247],#[103,158,172,181,182,237,247],#[0,14,69,79,93,102,103,158,181,182,236,237,247],#[5760,4000,2560,1440,640,160,0,14,122,79,93,102,103,263,743,1543,2663,4103,5863],#[23040,19360,16000,12960,10240,7840,5760,4000,2560,1440,640,160,0,160,640,1440,2560,4000,5760,7840,10240,12960,16000,19360,23040]]
def group13 : Market := ⟨11,true,fun i z => ((tariff13[ix13[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve13[j]?.getD #[])[s]?).getD 0⟩
def tariff14 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[1536,1600,1536,1344,1024,576,0]]
def ix14 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve14 : Array (Array ℤ) := #[#[1600],#[64,0,64,256,576,1024,1600],#[2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304],#[9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304],#[9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216]]
def group14 : Market := ⟨12,false,fun i z => ((tariff14[ix14[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve14[j]?.getD #[])[s]?).getD 0⟩
def tariff15 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[2304,2240,2048,1728,1280,704,0]]
def ix15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve15 : Array (Array ℤ) := #[#[2304],#[0,64,256,576,1024,1600,2304],#[2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304],#[9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304],#[9216,7744,6400,5184,4096,3136,2304,1600,1024,576,256,64,0,64,256,576,1024,1600,2304,3136,4096,5184,6400,7744,9216]]
def group15 : Market := ⟨12,true,fun i z => ((tariff15[ix15[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve15[j]?.getD #[])[s]?).getD 0⟩
def tariff16 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[8,0,68,51,68,42,1689],#[17,0,69,60,72,42,59],#[0,17,52,68,228,58,42]]
def ix16 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0]
def reserve16 : Array (Array ℤ) := #[#[109],#[102,110,42,58,42,68,52],#[1770,810,234,42,58,228,68,52,17,0,192,768,1728],#[15552,12288,9408,6912,4800,3072,1728,768,192,0,192,768,1728,3072,4800,6912,9408,12288,15552]]
def group16 : Market := ⟨13,false,fun i z => ((tariff16[ix16[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve16[j]?.getD #[])[s]?).getD 0⟩
def tariff17 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[46,81,111,52,111,0,22],#[149,89,119,155,111,0,60],#[89,149,89,119,212,59,0]]
def ix17 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0]
def reserve17 : Array (Array ℤ) := #[#[200],#[155,119,89,148,89,200,178],#[1728,768,192,0,59,212,119,89,149,89,281,857,1817],#[15552,12288,9408,6912,4800,3072,1728,768,192,0,192,768,1728,3072,4800,6912,9408,12288,15552]]
def group17 : Market := ⟨13,true,fun i z => ((tariff17[ix17[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve17[j]?.getD #[])[s]?).getD 0⟩
def tariff18 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,480,768,864,768,881,385],#[0,480,768,864,768,588,385]]
def ix18 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve18 : Array (Array ℤ) := #[#[1249],#[1249,769,481,385,481,684,864],#[7776,6144,4704,3456,2400,1536,864,384,96,0,96,384,864],#[7776,6144,4704,3456,2400,1536,864,384,96,0,96,384,864,1536,2400,3456,4704,6144,7776]]
def group18 : Market := ⟨14,false,fun i z => ((tariff18[ix18[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve18[j]?.getD #[])[s]?).getD 0⟩
def tariff19 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[426,714,810,864,768,595,0],#[122,176,506,560,464,176,0]]
def ix19 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve19 : Array (Array ℤ) := #[#[986],#[560,272,176,122,218,506,986],#[864,384,96,0,96,384,864,1536,2400,3456,4704,6144,7776],#[7776,6144,4704,3456,2400,1536,864,384,96,0,96,384,864,1536,2400,3456,4704,6144,7776]]
def group19 : Market := ⟨14,true,fun i z => ((tariff19[ix19[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve19[j]?.getD #[])[s]?).getD 0⟩
def tariff20 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[53,499,616,733,554,170,0],#[344,461,907,1024,845,461,0],#[344,461,1215,973,845,461,0]]
def ix20 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve20 : Array (Array ℤ) := #[#[1026],#[973,589,461,344,472,856,1050],#[1152,512,128,0,128,512,973,589,461,344,472,856,1496],#[10368,8192,6272,4608,3200,2048,1152,512,128,0,128,512,1152,2048,3200,4608,6272,8192,10368]]
def group20 : Market := ⟨15,false,fun i z => ((tariff20[ix20[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve20[j]?.getD #[])[s]?).getD 0⟩
def tariff21 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,387,566,745,566,438,54],#[0,387,771,950,771,438,259],#[0,387,771,1863,1141,387,259]]
def ix21 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve21 : Array (Array ℤ) := #[#[953],#[953,771,387,259,387,515,899],#[1411,771,387,259,387,515,899,512,128,0,128,512,1152],#[10368,8192,6272,4608,3200,2048,1152,512,128,0,128,512,1152,2048,3200,4608,6272,8192,10368]]
def group21 : Market := ⟨15,true,fun i z => ((tariff21[ix21[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve21[j]?.getD #[])[s]?).getD 0⟩
def tariff22 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,1180,1024,1152,1024,1385,1024],#[0,1150,1024,1152,1024,1152,1024]]
def ix22 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve22 : Array (Array ℤ) := #[#[2176],#[2176,1536,1152,1024,1152,1024,1152],#[10368,8192,6272,4608,3200,2048,1152,512,128,0,128,512,1152],#[10368,8192,6272,4608,3200,2048,1152,512,128,0,128,512,1152,2048,3200,4608,6272,8192,10368]]
def group22 : Market := ⟨16,false,fun i z => ((tariff22[ix22[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve22[j]?.getD #[])[s]?).getD 0⟩
def tariff23 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,1312,1024,1299,1041,1169,1041],#[0,1347,1024,1299,1024,1152,1041]]
def ix23 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve23 : Array (Array ℤ) := #[#[2193],#[2193,1553,1169,1041,1152,1024,1152],#[10368,8192,6272,4608,3200,2048,1152,512,128,0,128,512,1152],#[10368,8192,6272,4608,3200,2048,1152,512,128,0,128,512,1152,2048,3200,4608,6272,8192,10368]]
def group23 : Market := ⟨16,true,fun i z => ((tariff23[ix23[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve23[j]?.getD #[])[s]?).getD 0⟩
def tariff24 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[189,331,166,0,166,331,2340],#[0,256,422,587,422,256,398]]
def ix24 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve24 : Array (Array ℤ) := #[#[587],#[398,256,422,587,422,256,0],#[9216,6400,4096,2304,1024,256,0,256,1024,2304,4096,6400,9216]]
def group24 : Market := ⟨17,false,fun i z => ((tariff24[ix24[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve24[j]?.getD #[])[s]?).getD 0⟩
def tariff25 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[282,331,165,0,165,331,2247],#[0,256,422,587,422,256,305]]
def ix25 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve25 : Array (Array ℤ) := #[#[587],#[305,256,422,587,422,256,0],#[9216,6400,4096,2304,1024,256,0,256,1024,2304,4096,6400,9216]]
def group25 : Market := ⟨17,true,fun i z => ((tariff25[ix25[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve25[j]?.getD #[])[s]?).getD 0⟩
def tariff26 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[3456,3360,3072,2592,1920,1056,0]]
def ix26 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve26 : Array (Array ℤ) := #[#[3456],#[0,96,384,864,1536,2400,3456],#[3456,2400,1536,864,384,96,0,96,384,864,1536,2400,3456]]
def group26 : Market := ⟨18,false,fun i z => ((tariff26[ix26[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve26[j]?.getD #[])[s]?).getD 0⟩
def tariff27 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[3456,3360,3072,2592,1920,1056,0]]
def ix27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve27 : Array (Array ℤ) := #[#[3456],#[0,96,384,864,1536,2400,3456],#[3456,2400,1536,864,384,96,0,96,384,864,1536,2400,3456]]
def group27 : Market := ⟨18,true,fun i z => ((tariff27[ix27[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve27[j]?.getD #[])[s]?).getD 0⟩
def tariff28 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[304,254,103,0,102,254,542],#[0,288,440,542,439,288,238]]
def ix28 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve28 : Array (Array ℤ) := #[#[542],#[238,288,439,542,440,288,0],#[10368,7200,4608,2592,1152,288,0,288,1152,2592,4608,7200,10368]]
def group28 : Market := ⟨19,false,fun i z => ((tariff28[ix28[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve28[j]?.getD #[])[s]?).getD 0⟩
def tariff29 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[397,253,102,0,102,254,542],#[0,288,440,542,440,289,145]]
def ix29 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve29 : Array (Array ℤ) := #[#[542],#[145,289,440,542,440,288,0],#[10368,7200,4608,2592,1152,288,0,288,1152,2592,4608,7200,10368]]
def group29 : Market := ⟨19,true,fun i z => ((tariff29[ix29[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve29[j]?.getD #[])[s]?).getD 0⟩
def tariff30 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[125,0,128,34,586,546,436],#[110,0,384,2755,419,547,421]]
def ix30 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve30 : Array (Array ℤ) := #[#[546],#[421,547,419,512,128,0,110],#[4608,3200,2048,1152,512,128,0,128,512,1152,2048,3200,4608]]
def group30 : Market := ⟨20,false,fun i z => ((tariff30[ix30[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve30[j]?.getD #[])[s]?).getD 0⟩
def tariff31 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[294,422,294,1342,0,128,256],#[166,294,1495,294,128,0,128]]
def ix31 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve31 : Array (Array ℤ) := #[#[422],#[128,0,128,256,422,294,166],#[4608,3200,2048,1152,512,128,0,128,512,1152,2048,3200,4608]]
def group31 : Market := ⟨20,true,fun i z => ((tariff31[ix31[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve31[j]?.getD #[])[s]?).getD 0⟩
def tariff32 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,2112,3840,5184,6144,6720,6912]]
def ix32 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve32 : Array (Array ℤ) := #[#[6912],#[6912,4800,3072,1728,768,192,0],#[6912,4800,3072,1728,768,192,0,192,768,1728,3072,4800,6912]]
def group32 : Market := ⟨21,false,fun i z => ((tariff32[ix32[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve32[j]?.getD #[])[s]?).getD 0⟩
def tariff33 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[6912,6720,6144,5184,3840,2112,0]]
def ix33 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve33 : Array (Array ℤ) := #[#[6912],#[0,192,768,1728,3072,4800,6912],#[6912,4800,3072,1728,768,192,0,192,768,1728,3072,4800,6912]]
def group33 : Market := ⟨21,true,fun i z => ((tariff33[ix33[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve33[j]?.getD #[])[s]?).getD 0⟩
def tariff34 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[293,174,14,124,0,160,320],#[0,160,320,196,306,146,27]]
def ix34 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve34 : Array (Array ℤ) := #[#[320],#[27,146,306,196,320,160,0],#[5760,4000,2560,1440,640,160,0,160,640,1440,2560,4000,5760]]
def group34 : Market := ⟨22,false,fun i z => ((tariff34[ix34[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve34[j]?.getD #[])[s]?).getD 0⟩
def tariff35 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[255,465,31,128,0,163,323],#[0,163,323,195,292,132,68]]
def ix35 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve35 : Array (Array ℤ) := #[#[323],#[68,132,292,195,323,160,0],#[5760,4000,2560,1440,640,160,0,160,640,1440,2560,4000,5760]]
def group35 : Market := ⟨22,true,fun i z => ((tariff35[ix35[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve35[j]?.getD #[])[s]?).getD 0⟩
def tariff36 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[571,320,0,26,0,352,704],#[0,352,704,678,704,383,133]]
def ix36 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve36 : Array (Array ℤ) := #[#[703],#[133,383,704,678,704,352,0],#[12672,8800,5632,3168,1408,352,0,352,1408,3168,5632,8800,12672]]
def group36 : Market := ⟨23,false,fun i z => ((tariff36[ix36[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve36[j]?.getD #[])[s]?).getD 0⟩
def tariff37 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[696,352,0,58,0,352,1308],#[0,431,704,646,778,352,8]]
def ix37 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve37 : Array (Array ℤ) := #[#[704],#[8,352,704,646,704,352,0],#[12672,8800,5632,3168,1408,352,0,352,1408,3168,5632,8800,12672]]
def group37 : Market := ⟨23,true,fun i z => ((tariff37[ix37[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve37[j]?.getD #[])[s]?).getD 0⟩
def tariff38 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0]]
def ix38 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve38 : Array (Array ℤ) := #[#[128],#[4608,3200,2048,1152,512,128,0],#[4608,3200,2048,1152,512,128,0,128,512,1152,2048,3200,4608]]
def group38 : Market := ⟨24,false,fun i z => ((tariff38[ix38[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve38[j]?.getD #[])[s]?).getD 0⟩
def bookData : Array (Option Market) := #[none,none,none,none,none,none,none,none,none,none,some group0,some group1,some group2,some group3,some group4,some group5,some group6,some group7,some group8,some group9,some group10,some group11,some group12,some group13,some group14,some group15,some group16,some group17,some group18,some group19,some group20,some group21,some group22,some group23,some group24,some group25,some group26,some group27,some group28,some group29,some group30,some group31,some group32,some group33,some group34,some group35,some group36,some group37,some group38,none]
def book : Book := fun d a => (bookData[2*d+(if a then 1 else 0)]?).join
def row : Cell → ℤ := fun i => (#[0,768,1024,2139,1363,5451,1702,5037,3567,5994,1603,15056,1332,7811,8648,10746,1356,18595,1535,13451,22189,7072,2171,41808,1363,3261,3567,11347,0,20833,0,10747,4896,3457,5860,58464,0,3827,4361,18581,0,59040,0,10963,14407,4978,0,64800,1723] : Array ℤ)[i.val]?.getD 0
def col : Cell → ℤ := fun i => (#[0,22247,14612,12607,14572,21912,0,22386,10781,5621,4160,5621,10702,21976,14691,5621,1568,784,1568,5622,14682,12699,4240,784,0,784,4160,12556,14677,5621,1568,784,1568,5621,14601,22027,10823,5621,4240,5621,10734,0,36912,22027,14681,12649,14653,21908,0] : Array ℤ)[i.val]?.getD 0
def payAt (j : ℕ) : Bool := safeEntry 16 avail (j/2) (decide (j%2=1)) (book (j/2) (decide (j%2=1)))
def earns (i : Cell) := (avail i).all (fun s => decide ((16:ℤ)*value W i.val*r s.val+totalRent book i s ≤ row i+col s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem covers : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s => !(originalRules 4).all (fun v => permits v i s) || decide (s ∈ avail i)))=true := by decide +kernel
end BoardCell4
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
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
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell4
def projectionBank : Array (List ℕ) := #[[0, 1, 2, 3, 4, 5, 6],[5],[6],[0]]
def projectionIndex : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,3,0]
def physicalProjections : ProjectionMenu := fun a i =>
  (projectionBank[projectionIndex[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem actualProjection (a : Bool) (i s : Cell) (h : s∈avail i) :
    component a s∈physicalProjections a i := by
  have H : ∀ (b : Bool) (j : Cell), (avail j).all (fun t =>
    decide (component b t∈physicalProjections b j))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (H a i) s h)
def quickPay (j : ℕ) : Bool := compressedEntry 16 physicalProjections (j/2) (decide (j%2=1)) (book (j/2) (decide (j%2=1)))
theorem originalPay (j : ℕ) (ok : quickPay j=true) : payAt j=true := projectionEntrySound 16 physicalProjections avail actualProjection _ _ _ ok
end BoardCell4
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell4
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment0 : ((List.range 4).map (fun h => h+2)).all quickPay=true := by decide +kernel
theorem payment0 : ((List.range 4).map (fun h => h+2)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment0 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance0 : ((List.finRange 49).filter (fun i => i.val/7=0)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment1 : ((List.range 4).map (fun h => h+6)).all quickPay=true := by decide +kernel
theorem payment1 : ((List.range 4).map (fun h => h+6)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment1 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance1 : ((List.finRange 49).filter (fun i => i.val/7=1)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment2 : ((List.range 4).map (fun h => h+10)).all quickPay=true := by decide +kernel
theorem payment2 : ((List.range 4).map (fun h => h+10)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment2 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance2 : ((List.finRange 49).filter (fun i => i.val/7=2)).all earns=true := by decide +kernel
end BoardCell4
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell4
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment3 : ((List.range 4).map (fun h => h+14)).all quickPay=true := by decide +kernel
theorem payment3 : ((List.range 4).map (fun h => h+14)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment3 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance3 : ((List.finRange 49).filter (fun i => i.val/7=3)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment4 : ((List.range 4).map (fun h => h+18)).all quickPay=true := by decide +kernel
theorem payment4 : ((List.range 4).map (fun h => h+18)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment4 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance4 : ((List.finRange 49).filter (fun i => i.val/7=4)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment5 : ((List.range 4).map (fun h => h+22)).all quickPay=true := by decide +kernel
theorem payment5 : ((List.range 4).map (fun h => h+22)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment5 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance5 : ((List.finRange 49).filter (fun i => i.val/7=5)).all earns=true := by decide +kernel
end BoardCell4
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell4
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment6 : ((List.range 4).map (fun h => h+26)).all quickPay=true := by decide +kernel
theorem payment6 : ((List.range 4).map (fun h => h+26)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment6 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance6 : ((List.finRange 49).filter (fun i => i.val/7=6)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment7 : ((List.range 4).map (fun h => h+30)).all quickPay=true := by decide +kernel
theorem payment7 : ((List.range 4).map (fun h => h+30)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment7 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment8 : ((List.range 4).map (fun h => h+34)).all quickPay=true := by decide +kernel
theorem payment8 : ((List.range 4).map (fun h => h+34)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment8 k hk))
end BoardCell4
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell4
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment9 : ((List.range 4).map (fun h => h+38)).all quickPay=true := by decide +kernel
theorem payment9 : ((List.range 4).map (fun h => h+38)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment9 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment10 : ((List.range 4).map (fun h => h+42)).all quickPay=true := by decide +kernel
theorem payment10 : ((List.range 4).map (fun h => h+42)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment10 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment11 : ((List.range 4).map (fun h => h+46)).all quickPay=true := by decide +kernel
theorem payment11 : ((List.range 4).map (fun h => h+46)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment11 k hk))
end BoardCell4
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell4
theorem closes (q : Equiv.Perm Cell) (ok : ∀v∈originalRules 4,livesIn q v) : trueScore q ≤ 57184 := by
  apply trueBoardUpper 16 avail book row col 57184 _ _ _ (by decide) q (directSeatAdmission 4 avail covers q ok)
  · intro d hd a
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    let j := 2*d+(if a then 1 else 0)
    have bounds : 2 ≤ j ∧ j<50 := by cases a <;> simp only [j,Bool.false_eq_true,if_false,if_true] <;> omega
    have actual : payAt j=true := by
      by_cases b0 : j<6
      · apply List.all_eq_true.mp payment0 j
        exact List.mem_map.mpr ⟨j-2,List.mem_range.mpr (by omega),by omega⟩
      by_cases b1 : j<10
      · apply List.all_eq_true.mp payment1 j
        exact List.mem_map.mpr ⟨j-6,List.mem_range.mpr (by omega),by omega⟩
      by_cases b2 : j<14
      · apply List.all_eq_true.mp payment2 j
        exact List.mem_map.mpr ⟨j-10,List.mem_range.mpr (by omega),by omega⟩
      by_cases b3 : j<18
      · apply List.all_eq_true.mp payment3 j
        exact List.mem_map.mpr ⟨j-14,List.mem_range.mpr (by omega),by omega⟩
      by_cases b4 : j<22
      · apply List.all_eq_true.mp payment4 j
        exact List.mem_map.mpr ⟨j-18,List.mem_range.mpr (by omega),by omega⟩
      by_cases b5 : j<26
      · apply List.all_eq_true.mp payment5 j
        exact List.mem_map.mpr ⟨j-22,List.mem_range.mpr (by omega),by omega⟩
      by_cases b6 : j<30
      · apply List.all_eq_true.mp payment6 j
        exact List.mem_map.mpr ⟨j-26,List.mem_range.mpr (by omega),by omega⟩
      by_cases b7 : j<34
      · apply List.all_eq_true.mp payment7 j
        exact List.mem_map.mpr ⟨j-30,List.mem_range.mpr (by omega),by omega⟩
      by_cases b8 : j<38
      · apply List.all_eq_true.mp payment8 j
        exact List.mem_map.mpr ⟨j-34,List.mem_range.mpr (by omega),by omega⟩
      by_cases b9 : j<42
      · apply List.all_eq_true.mp payment9 j
        exact List.mem_map.mpr ⟨j-38,List.mem_range.mpr (by omega),by omega⟩
      by_cases b10 : j<46
      · apply List.all_eq_true.mp payment10 j
        exact List.mem_map.mpr ⟨j-42,List.mem_range.mpr (by omega),by omega⟩
      have b11 : j<50 := bounds.2
      apply List.all_eq_true.mp payment11 j
      exact List.mem_map.mpr ⟨j-46,List.mem_range.mpr (by omega),by omega⟩
    have oddIndex : (2*d+1)/2=d := by omega
    cases a <;> simpa [payAt,j,oddIndex] using actual
  · intro i s hs
    have b : i.val/7 < 7 := by have := i.isLt; omega
    have e : earns i=true := by
      interval_cases h : i.val/7
      · exact List.all_eq_true.mp balance0 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance1 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance2 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance3 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance4 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance5 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance6 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · decide +kernel
end BoardCell4
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell5
def menus : Array (List Cell) := #[[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47],[41],[48],[42],[0]]
def avail : Seats := fun i => (menus[(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,4,0] : Array ℕ)[i.val]?.getD 0]?).getD []
def tariff0 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[485,373,530,187,526,0,10489],#[558,484,372,298,186,112,0],#[558,446,372,8514,186,73,0],#[558,446,372,260,186,73,0],#[558,446,372,279,186,73,0],#[558,484,2957,484,512,112,0]]
def ix0 : Array ℕ := #[0,0,0,0,1,0,0,0,0,2,0,0,0,0,2,0,0,0,0,3,0,0,0,0,4,0,0,0,0,2,0,0,0,0,2,0,0,0,0,5,0,0,0,0,6,0,0,0,0]
def reserve0 : Array (Array ℤ) := #[#[2377],#[1893,2005,2079,2191,2265,2377,2451],#[1335,1447,1521,1633,1707,1819,1893,2005,2079,2191,2265,2377,2451],#[777,889,963,1075,1149,1261,1335,1447,1521,1633,1707,1819,1893,2006,2080,2192,2266,2378,2453],#[258,332,444,518,630,704,816,890,1002,1076,1188,1262,1374,1448,1560,1634,1746,1820,1933,2007,2119,2193,2305,2380,2492],#[3600,1600,400,0,73,185,259,371,445,557,631,743,817,929,1003,1115,1189,1301,1375,1487,1561,1673,1747,1860,1934,2046,2120,2232,2632,3832,5832],#[32400,25600,19600,14400,10000,6400,3600,1600,400,0,73,185,259,371,445,557,631,743,817,929,1003,1115,1189,1302,1376,1488,1562,1674,2074,3274,5274,8074,11674,16074,21274,27274,34074],#[90000,78400,67600,57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,73,185,279,372,446,557,631,744,837,930,1004,1116,1516,2716,4716,7516,11116,15516,20716,26716,33516,41116,49516,58716,68716,79516,91116],#[176400,160000,144400,129600,115600,102400,90000,78400,67600,57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,112,512,484,884,484,558,958,2158,4158,6958,10558,14958,20158,26158,32958,40558,48958,58158,68158,78958,90558,102958,116158,130158,144958,160558,176958],#[291600,270400,250000,230400,211600,193600,176400,160000,144400,129600,115600,102400,90000,78400,67600,57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600,67600,78400,90000,102400,115600,129600,144400,160000,176400,193600,211600,230400,250000,270400,291600]]
def group0 : Market := ⟨5,false,fun i z => ((tariff0[ix0[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve0[j]?.getD #[])[s]?).getD 0⟩
def tariff1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,68,136,204,271,339,407],#[0,68,136,204,4385,339,407],#[0,68,468,671,271,339,407]]
def ix1 : Array ℕ := #[0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,2,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,3,0,0,0,0]
def reserve1 : Array (Array ℤ) := #[#[1830],#[1830,1762,1694,1626,1559,1491,1423],#[1830,1762,1694,1626,1559,1491,1423,1355,1288,1220,1152,1084,1017],#[1830,1762,1694,1627,1559,1491,1423,1355,1288,1220,1152,1084,1017,949,881,813,746,678,610],#[1831,1763,1695,1627,1559,1491,1423,1355,1288,1220,1152,1084,1017,949,881,813,746,678,610,542,475,407,339,271,204],#[5228,3228,2028,1628,1560,1492,1424,1356,1288,1220,1152,1084,1017,949,881,813,746,678,610,542,475,407,339,271,204,136,68,0,400,1600,3600],#[33621,26821,20821,15621,11221,7621,4821,2821,1621,1221,1153,1085,1017,949,881,813,746,678,610,542,475,407,339,271,204,136,68,0,400,1600,3600,6400,10000,14400,19600,25600,32400],#[90814,79214,68414,58414,49214,40814,33214,26414,20414,15214,10814,7214,4414,2414,1214,814,746,678,610,542,475,407,339,271,204,136,68,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600,67600,78400,90000],#[176807,160407,144807,130007,116007,102807,90407,78807,68007,58007,48807,40407,32807,26007,20007,14807,10407,6807,4007,2007,807,407,339,271,671,468,68,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600,67600,78400,90000,102400,115600,129600,144400,160000,176400],#[291600,270400,250000,230400,211600,193600,176400,160000,144400,129600,115600,102400,90000,78400,67600,57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600,67600,78400,90000,102400,115600,129600,144400,160000,176400,193600,211600,230400,250000,270400,291600]]
def group1 : Market := ⟨5,true,fun i z => ((tariff1[ix1[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve1[j]?.getD #[])[s]?).getD 0⟩
def tariff2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[600,800,745,0,598,508,708],#[0,200,603,5506,1403,1603,1803],#[0,200,800,1000,8949,10661,18968],#[0,2104,1308,1508,1308,708,108]]
def ix2 : Array ℕ := #[0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve2 : Array (Array ℤ) := #[#[908],#[308,108,308,908,600,400,200],#[308,108,308,908,1000,400,200,0,200,800,1800,3200,5000],#[308,108,308,908,1508,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200],#[7308,5108,3308,1908,908,308,108,308,908,1508,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200,28800],#[28800,24200,20000,16200,12800,9800,7200,5000,3200,1800,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200,28800,33800,39200,45000,51200,57800,64800],#[64800,57800,51200,45000,39200,33800,28800,24200,20000,16200,12800,9800,7200,5000,3200,1800,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200,28800,33800,39200,45000,51200,57800,64800],#[115200,105800,96800,88200,80000,72200,64800,57800,51200,45000,39200,33800,28800,24200,20000,16200,12800,9800,7200,5000,3200,1800,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200,28800,33800,39200,45000,51200,57800,64800],#[115200,105800,96800,88200,80000,72200,64800,57800,51200,45000,39200,33800,28800,24200,20000,16200,12800,9800,7200,5000,3200,1800,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200,28800,33800,39200,45000,51200,57800,64800,72200,80000,88200,96800,105800,115200]]
def group2 : Market := ⟨6,false,fun i z => ((tariff2[ix2[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve2[j]?.getD #[])[s]?).getD 0⟩
def tariff3 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,1400,2400,3000,3330,3530,4112],#[0,330,1730,2730,4130,4712,12407],#[0,200,1600,2600,10068,3782,5182],#[0,2850,2400,3112,3712,3912,4112]]
def ix3 : Array ℕ := #[0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve3 : Array (Array ℤ) := #[#[7842],#[7842,6442,5442,4842,4512,4312,3730],#[8094,7512,6112,5112,4512,4312,3982,3400,2000,1000,400,200,0],#[11312,9112,7312,5912,4912,4312,4112,3912,3200,1800,800,200,0,200,800,1800,3200,5000,7200],#[32912,28312,24112,20312,16912,13912,11312,9112,7312,5912,4912,4312,4112,3912,3200,1800,800,200,0,200,800,1800,3200,5000,7200],#[64800,57800,51200,45000,39200,33800,28800,24200,20000,16200,12800,9800,7200,5000,3200,1800,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200,28800],#[115200,105800,96800,88200,80000,72200,64800,57800,51200,45000,39200,33800,28800,24200,20000,16200,12800,9800,7200,5000,3200,1800,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200,28800],#[115200,105800,96800,88200,80000,72200,64800,57800,51200,45000,39200,33800,28800,24200,20000,16200,12800,9800,7200,5000,3200,1800,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200,28800,33800,39200,45000,51200,57800,64800],#[115200,105800,96800,88200,80000,72200,64800,57800,51200,45000,39200,33800,28800,24200,20000,16200,12800,9800,7200,5000,3200,1800,800,200,0,200,800,1800,3200,5000,7200,9800,12800,16200,20000,24200,28800,33800,39200,45000,51200,57800,64800,72200,80000,88200,96800,105800,115200]]
def group3 : Market := ⟨6,true,fun i z => ((tariff3[ix3[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve3[j]?.getD #[])[s]?).getD 0⟩
def tariff4 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[12,10,8,6,4,2,0],#[10,8,2107,9962,2,0,42054],#[10,8,6,4,2,0,7429]]
def ix4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,3]
def reserve4 : Array (Array ℤ) := #[#[26],#[26,28,30,32,34,36,38],#[14,16,18,20,22,24,26,28,30,32,34,36,38],#[4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,634,2434,5434],#[9600,5400,2400,600,0,2,4,6,8,10,12,14,16,18,20,22,622,2422,5422,9622,15022,21622,29422,38422,48622],#[56029,45829,36829,29029,21600,15000,9600,5400,2400,600,0,2,4,6,8,10,610,2410,5410,9610,15010,21610,29410,38410,48610,60010,72610,86410,101410,117610,135010],#[142429,125029,108829,93829,80029,67429,56029,45829,36829,29029,21600,15000,9600,5400,2400,600,0,2,4,6,8,10,610,2410,5410,9610,15010,21610,29410,38410,48610,60010,72610,86410,101410,117610,135010],#[264600,240000,216600,194400,173400,153600,135000,117600,101400,86400,72600,60000,48600,38400,29400,21600,15000,9600,5400,2400,600,0,600,2400,5400,9600,15000,21600,29400,38400,48600,60000,72600,86400,101400,117600,135000,153600,173400,194400,216600,240000,264600]]
def group4 : Market := ⟨7,false,fun i z => ((tariff4[ix4[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve4[j]?.getD #[])[s]?).getD 0⟩
def tariff5 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[12,10,8,6,8,6,0],#[12,10,8,6,4,2,0],#[12,10,16251,9849,4,2,0],#[12,10,8,6,4,558,0],#[12,10,8,6,4,933,0],#[10,8,6,4,6,0,600]]
def ix5 : Array ℕ := #[0,0,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,6]
def reserve5 : Array (Array ℤ) := #[#[28],#[16,18,20,22,24,26,28],#[4,6,8,10,12,14,16,18,20,22,24,26,28],#[6000,3000,1200,600,0,6,4,6,8,10,12,14,16,18,20,22,24,26,28],#[49200,39000,30000,22200,15600,10200,6000,3000,1200,600,0,6,4,6,8,10,12,14,16,18,20,22,622,2422,5422],#[135600,118200,102000,87000,73200,60600,49200,39000,30000,22200,15600,10200,6000,3000,1200,600,0,6,4,6,8,10,610,2410,5410,9610,15010,21610,29410,38410,48610],#[135600,118200,102000,87000,73200,60600,49200,39000,30000,22200,15600,10200,6000,3000,1200,600,0,6,4,6,8,10,610,2410,5410,9610,15010,21610,29410,38410,48610,60010,72610,86410,101410,117610,135010],#[264600,240000,216600,194400,173400,153600,135000,117600,101400,86400,72600,60000,48600,38400,29400,21600,15000,9600,5400,2400,600,0,600,2400,5400,9600,15000,21600,29400,38400,48600,60000,72600,86400,101400,117600,135000,153600,173400,194400,216600,240000,264600]]
def group5 : Market := ⟨7,true,fun i z => ((tariff5[ix5[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve5[j]?.getD #[])[s]?).getD 0⟩
def tariff6 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[1411,1333,753,456,567,310,0],#[1501,1153,843,954,696,400,0],#[1501,1153,843,954,696,2230,0],#[1101,843,1200,1600,1200,0,110]]
def ix6 : Array ℕ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve6 : Array (Array ℤ) := #[#[2252],#[843,1101,1501,1796,1686,1944,2254],#[510,110,0,400,696,953,843,1101,1501,1797,1686,1944,2254],#[14510,10110,6510,3710,1710,510,110,0,400,696,953,843,1101,1501,1797,1686,1944,2254,2602],#[57710,48510,40110,32510,25710,19710,14510,10110,6510,3710,1710,510,110,0,400,1600,1200,843,1101,1501,2701,4701,7501,11101,15501],#[129600,115600,102400,90000,78400,67600,57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600],#[129600,115600,102400,90000,78400,67600,57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600,67600,78400,90000,102400,115600,129600]]
def group6 : Market := ⟨8,false,fun i z => ((tariff6[ix6[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve6[j]?.getD #[])[s]?).getD 0⟩
def tariff7 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[1207,807,805,405,402,2,0],#[1207,1205,805,802,402,1372,0],#[1207,1205,805,802,402,400,0],#[1207,1205,1605,1205,805,400,0]]
def ix7 : Array ℕ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve7 : Array (Array ℤ) := #[#[2413],#[1207,1607,1609,2009,2011,2411,2414],#[0,400,402,802,805,1205,1207,1607,1609,2009,2012,2412,2414],#[14400,10000,6400,3600,1600,400,0,400,402,802,805,1205,1207,1607,1609,2009,2012,2412,2414],#[57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,800,1205,1605,1205,1207,1607,2807,4807,7607,11207,15607],#[129600,115600,102400,90000,78400,67600,57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600],#[129600,115600,102400,90000,78400,67600,57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600,67600,78400,90000,102400,115600,129600]]
def group7 : Market := ⟨8,true,fun i z => ((tariff7[ix7[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve7[j]?.getD #[])[s]?).getD 0⟩
def tariff8 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[439,293,1247,747,1243,0,136],#[0,600,2403,9106,1268,1404,161],#[439,293,893,747,600,0,136],#[585,439,1039,1346,746,146,0]]
def ix8 : Array ℕ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0]
def reserve8 : Array (Array ℤ) := #[#[1185],#[746,893,293,439,585,1185,1332],#[746,893,293,439,585,1185,1332,732,878,1024,1624,3424,6424],#[5400,2400,600,0,146,746,1346,1039,439,585,1185,2985,5985,10185,15585,22185,29985,38985,49185],#[48600,38400,29400,21600,15000,9600,5400,2400,600,0,146,746,1346,1039,439,585,1185,2985,5985,10185,15585,22185,29985,38985,49185],#[135000,117600,101400,86400,72600,60000,48600,38400,29400,21600,15000,9600,5400,2400,600,0,600,2400,5400,9600,15000,21600,29400,38400,48600,60000,72600,86400,101400,117600,135000]]
def group8 : Market := ⟨9,false,fun i z => ((tariff8[ix8[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve8[j]?.getD #[])[s]?).getD 0⟩
def tariff9 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[74,4,604,534,958,0,328],#[70,0,600,7728,858,1187,723],#[74,4,604,534,464,0,328],#[74,275,2921,6315,464,0,600]]
def ix9 : Array ℕ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0]
def reserve9 : Array (Array ℤ) := #[#[607],#[534,603,4,74,144,608,279],#[464,534,603,4,74,538,608,279,78,148,748,2548,5548],#[6000,3000,1200,600,0,464,1064,875,275,74,674,2474,5474,9674,15074,21674,29474,38474,48674],#[49200,39000,30000,22200,15600,10200,6000,3000,1200,600,0,464,1064,875,275,74,674,2474,5474,9674,15074,21674,29474,38474,48674],#[135000,117600,101400,86400,72600,60000,48600,38400,29400,21600,15000,9600,5400,2400,600,0,600,2400,5400,9600,15000,21600,29400,38400,48600,60000,72600,86400,101400,117600,135000]]
def group9 : Market := ⟨9,true,fun i z => ((tariff9[ix9[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve9[j]?.getD #[])[s]?).getD 0⟩
def tariff10 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,735,623,223,623,1545,1945],#[0,735,4019,1721,4961,1721,1945],#[0,921,1321,1721,13420,1908,2131],#[0,921,9842,1721,1945,1545,2131]]
def ix10 : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0]
def reserve10 : Array (Array ℤ) := #[#[3889],#[3890,3490,3266,3666,3266,2345,1945],#[4076,3676,3453,3666,3266,2531,1945,1545,1945,1721,1321,400,0],#[16531,12131,8531,5731,3731,2531,1945,1545,1945,1721,1321,400,0,400,1600,3600,6400,10000,14400],#[57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600]]
def group10 : Market := ⟨10,false,fun i z => ((tariff10[ix10[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve10[j]?.getD #[])[s]?).getD 0⟩
def tariff11 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[2138,1738,1338,938,800,400,0],#[2138,1738,1600,1200,800,400,0],#[2138,1738,2138,1738,11709,400,0]]
def ix11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0]
def reserve11 : Array (Array ℤ) := #[#[4276],#[2138,2538,2938,3338,3476,3876,4276],#[0,400,800,1200,1600,1738,2138,2538,2938,3338,3476,3876,4276],#[14400,10000,6400,3600,1600,400,0,400,800,1738,2138,1738,2138,2538,3738,5738,8538,12138,16538],#[57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600]]
def group11 : Market := ⟨10,true,fun i z => ((tariff11[ix11[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve11[j]?.getD #[])[s]?).getD 0⟩
def tariff12 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[349,146,79,135,58,0,8429],#[293,349,282,214,261,670,0],#[303,496,292,214,271,203,0],#[303,350,292,214,271,203,0]]
def ix12 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0]
def reserve12 : Array (Array ℤ) := #[#[642],#[293,496,563,507,585,643,596],#[0,203,271,214,292,350,303,506,564,517,595,653,606],#[36000,25000,16000,9000,4000,1000,0,203,271,214,292,350,303,1303,4303,9303,16303,25303,36303],#[144000,121000,100000,81000,64000,49000,36000,25000,16000,9000,4000,1000,0,1000,4000,9000,16000,25000,36000,49000,64000,81000,100000,121000,144000]]
def group12 : Market := ⟨11,false,fun i z => ((tariff12[ix12[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve12[j]?.getD #[])[s]?).getD 0⟩
def tariff13 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[64,0,191,128,191,255,318],#[0,64,0,191,127,191,254],#[0,64,666,64,254,191,254],#[0,64,885,1885,885,191,382]]
def ix13 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0]
def reserve13 : Array (Array ℤ) := #[#[445],#[382,445,255,318,254,191,128],#[636,445,382,445,255,318,254,191,128,64,128,64,0],#[36382,25382,16382,9382,4382,1382,382,191,885,1885,885,64,0,1000,4000,9000,16000,25000,36000],#[144000,121000,100000,81000,64000,49000,36000,25000,16000,9000,4000,1000,0,1000,4000,9000,16000,25000,36000,49000,64000,81000,100000,121000,144000]]
def group13 : Market := ⟨11,true,fun i z => ((tariff13[ix13[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve13[j]?.getD #[])[s]?).getD 0⟩
def tariff14 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[9600,10000,9600,8400,6400,3600,0]]
def ix14 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve14 : Array (Array ℤ) := #[#[10000],#[400,0,400,1600,3600,6400,10000],#[14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400],#[57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400],#[57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600]]
def group14 : Market := ⟨12,false,fun i z => ((tariff14[ix14[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve14[j]?.getD #[])[s]?).getD 0⟩
def tariff15 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[14400,14000,12800,10800,8000,4400,0]]
def ix15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve15 : Array (Array ℤ) := #[#[14400],#[0,400,1600,3600,6400,10000,14400],#[14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400],#[57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400],#[57600,48400,40000,32400,25600,19600,14400,10000,6400,3600,1600,400,0,400,1600,3600,6400,10000,14400,19600,25600,32400,40000,48400,57600]]
def group15 : Market := ⟨12,true,fun i z => ((tariff15[ix15[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve15[j]?.getD #[])[s]?).getD 0⟩
def tariff16 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[13,313,652,363,642,0,10429],#[582,293,647,932,643,0,511],#[303,582,299,653,1164,290,0]]
def ix16 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0]
def reserve16 : Array (Array ℤ) := #[#[945],#[932,647,293,582,303,946,592],#[10800,4800,1200,0,290,1164,653,299,582,303,1503,5103,11103],#[97200,76800,58800,43200,30000,19200,10800,4800,1200,0,1200,4800,10800,19200,30000,43200,58800,76800,97200]]
def group16 : Market := ⟨13,false,fun i z => ((tariff16[ix16[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve16[j]?.getD #[])[s]?).getD 0⟩
def tariff17 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[1,0,502,355,502,144,10826],#[0,111,466,467,466,107,254],#[0,147,1347,502,1232,143,254]]
def ix17 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0]
def reserve17 : Array (Array ℤ) := #[#[609],#[609,609,365,254,107,466,467],#[11054,5054,1454,254,143,1232,502,1347,147,0,1200,4800,10800],#[97200,76800,58800,43200,30000,19200,10800,4800,1200,0,1200,4800,10800,19200,30000,43200,58800,76800,97200]]
def group17 : Market := ⟨13,true,fun i z => ((tariff17[ix17[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve17[j]?.getD #[])[s]?).getD 0⟩
def tariff18 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[2286,3644,4943,5400,4800,3000,0],#[1143,2299,3657,6657,3657,1857,0]]
def ix18 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve18 : Array (Array ℤ) := #[#[6543],#[4257,2899,1743,1143,1743,3543,6543],#[5400,2400,600,0,600,2400,5400,9600,15000,21600,29400,38400,48600],#[48600,38400,29400,21600,15000,9600,5400,2400,600,0,600,2400,5400,9600,15000,21600,29400,38400,48600]]
def group18 : Market := ⟨14,false,fun i z => ((tariff18[ix18[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve18[j]?.getD #[])[s]?).getD 0⟩
def tariff19 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,3000,4800,5400,4800,4200,2400],#[0,3000,4800,5400,4800,3000,2400]]
def ix19 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve19 : Array (Array ℤ) := #[#[7800],#[7800,4800,3000,2400,3000,3600,5400],#[48600,38400,29400,21600,15000,9600,5400,2400,600,0,600,2400,5400],#[48600,38400,29400,21600,15000,9600,5400,2400,600,0,600,2400,5400,9600,15000,21600,29400,38400,48600]]
def group19 : Market := ⟨14,true,fun i z => ((tariff19[ix19[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve19[j]?.getD #[])[s]?).getD 0⟩
def tariff20 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[12,2412,4360,5689,4360,3978,0],#[12,2412,16419,5689,4360,3978,0],#[12,1960,4360,5160,6912,1960,0]]
def ix20 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve20 : Array (Array ℤ) := #[#[5172],#[5160,2760,812,12,812,2772,5172],#[7200,3200,800,0,800,2760,5160,2760,812,12,812,3212,7212],#[64800,51200,39200,28800,20000,12800,7200,3200,800,0,800,3200,7200,12800,20000,28800,39200,51200,64800]]
def group20 : Market := ⟨15,false,fun i z => ((tariff20[ix20[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve20[j]?.getD #[])[s]?).getD 0⟩
def tariff21 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,4461,4484,5144,4344,2695,295],#[456,2400,4940,5600,4800,2400,0],#[456,2400,4800,5600,7449,2400,0]]
def ix21 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0]
def reserve21 : Array (Array ℤ) := #[#[5600],#[5600,3200,1256,456,1256,3656,5600],#[7200,3200,800,0,800,3200,5600,3200,1256,456,1256,3656,7656],#[64800,51200,39200,28800,20000,12800,7200,3200,800,0,800,3200,7200,12800,20000,28800,39200,51200,64800]]
def group21 : Market := ⟨15,true,fun i z => ((tariff21[ix21[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve21[j]?.getD #[])[s]?).getD 0⟩
def tariff22 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,8192,6400,7200,6400,8652,6022],#[0,8192,6400,7944,6400,6822,6022]]
def ix22 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve22 : Array (Array ℤ) := #[#[13222],#[13222,9222,6822,6022,6822,6400,7200],#[64800,51200,39200,28800,20000,12800,7200,3200,800,0,800,3200,7200],#[64800,51200,39200,28800,20000,12800,7200,3200,800,0,800,3200,7200,12800,20000,28800,39200,51200,64800]]
def group22 : Market := ⟨16,false,fun i z => ((tariff22[ix22[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve22[j]?.getD #[])[s]?).getD 0⟩
def tariff23 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,7371,6400,8070,6400,7200,6400],#[0,7371,6400,7200,6400,8172,6400]]
def ix23 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve23 : Array (Array ℤ) := #[#[13600],#[13600,9600,7200,6400,7200,6400,7200],#[64800,51200,39200,28800,20000,12800,7200,3200,800,0,800,3200,7200],#[64800,51200,39200,28800,20000,12800,7200,3200,800,0,800,3200,7200,12800,20000,28800,39200,51200,64800]]
def group23 : Market := ⟨16,true,fun i z => ((tariff23[ix23[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve23[j]?.getD #[])[s]?).getD 0⟩
def tariff24 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[1187,2012,1002,0,998,2004,3604],#[0,1600,2606,3604,2602,1592,2417]]
def ix24 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve24 : Array (Array ℤ) := #[#[3604],#[2417,1592,2602,3604,2606,1600,0],#[57600,40000,25600,14400,6400,1600,0,1600,6400,14400,25600,40000,57600]]
def group24 : Market := ⟨17,false,fun i z => ((tariff24[ix24[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve24[j]?.getD #[])[s]?).getD 0⟩
def tariff25 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[782,2012,1002,0,1002,2008,3608],#[0,1600,2606,3608,2606,1596,2826]]
def ix25 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve25 : Array (Array ℤ) := #[#[3608],#[2826,1596,2606,3608,2606,1600,0],#[57600,40000,25600,14400,6400,1600,0,1600,6400,14400,25600,40000,57600]]
def group25 : Market := ⟨17,true,fun i z => ((tariff25[ix25[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve25[j]?.getD #[])[s]?).getD 0⟩
def tariff26 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[21600,21000,19200,16200,12000,6600,0]]
def ix26 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve26 : Array (Array ℤ) := #[#[21600],#[0,600,2400,5400,9600,15000,21600],#[21600,15000,9600,5400,2400,600,0,600,2400,5400,9600,15000,21600]]
def group26 : Market := ⟨18,false,fun i z => ((tariff26[ix26[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve26[j]?.getD #[])[s]?).getD 0⟩
def tariff27 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[21600,21000,19200,16200,12000,6600,0]]
def ix27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve27 : Array (Array ℤ) := #[#[21600],#[0,600,2400,5400,9600,15000,21600],#[21600,15000,9600,5400,2400,600,0,600,2400,5400,9600,15000,21600]]
def group27 : Market := ⟨18,true,fun i z => ((tariff27[ix27[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve27[j]?.getD #[])[s]?).getD 0⟩
def tariff28 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[2777,2402,602,0,598,2394,4194],#[0,1800,3596,4194,3592,1792,1417]]
def ix28 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve28 : Array (Array ℤ) := #[#[4194],#[1417,1792,3592,4194,3596,1800,0],#[64800,45000,28800,16200,7200,1800,0,1800,7200,16200,28800,45000,64800]]
def group28 : Market := ⟨19,false,fun i z => ((tariff28[ix28[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve28[j]?.getD #[])[s]?).getD 0⟩
def tariff29 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[2372,2402,602,0,602,2398,4198],#[0,1800,3596,4198,3596,1796,1826]]
def ix29 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]
def reserve29 : Array (Array ℤ) := #[#[4198],#[1826,1796,3596,4198,3596,1800,0],#[64800,45000,28800,16200,7200,1800,0,1800,7200,16200,28800,45000,64800]]
def group29 : Market := ⟨19,true,fun i z => ((tariff29[ix29[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve29[j]?.getD #[])[s]?).getD 0⟩
def tariff30 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[3342,2542,1742,0,800,0,800],#[2542,3342,2542,16859,2542,800,0]]
def ix30 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve30 : Array (Array ℤ) := #[#[3342],#[0,800,1600,3342,2542,3342,2542],#[28800,20000,12800,7200,3200,800,0,800,3200,7200,12800,20000,28800]]
def group30 : Market := ⟨20,false,fun i z => ((tariff30[ix30[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve30[j]?.getD #[])[s]?).getD 0⟩
def tariff31 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[623,0,3715,7846,262,1062,1567],#[0,505,9678,505,768,1568,944]]
def ix31 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
def reserve31 : Array (Array ℤ) := #[#[1567],#[944,1568,768,505,1305,505,0],#[28800,20000,12800,7200,3200,800,0,800,3200,7200,12800,20000,28800]]
def group31 : Market := ⟨20,true,fun i z => ((tariff31[ix31[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve31[j]?.getD #[])[s]?).getD 0⟩
def tariff32 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[43200,42000,38400,32400,24000,13200,0]]
def ix32 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve32 : Array (Array ℤ) := #[#[43200],#[0,1200,4800,10800,19200,30000,43200],#[43200,30000,19200,10800,4800,1200,0,1200,4800,10800,19200,30000,43200]]
def group32 : Market := ⟨21,false,fun i z => ((tariff32[ix32[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve32[j]?.getD #[])[s]?).getD 0⟩
def tariff33 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[0,13200,24000,32400,38400,42000,43200]]
def ix33 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve33 : Array (Array ℤ) := #[#[43200],#[43200,30000,19200,10800,4800,1200,0],#[43200,30000,19200,10800,4800,1200,0,1200,4800,10800,19200,30000,43200]]
def group33 : Market := ⟨21,true,fun i z => ((tariff33[ix33[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve33[j]?.getD #[])[s]?).getD 0⟩
def tariff34 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[1485,2487,1000,0,874,1874,1207],#[792,126,1682,4615,1000,0,514]]
def ix34 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve34 : Array (Array ℤ) := #[#[1999],#[514,0,1000,2000,1126,126,792],#[36000,25000,16000,9000,4000,1000,0,1000,4000,9000,16000,25000,36000]]
def group34 : Market := ⟨22,false,fun i z => ((tariff34[ix34[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve34[j]?.getD #[])[s]?).getD 0⟩
def tariff35 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[131,1131,131,538,0,1000,618],#[513,131,1131,593,1127,0,1000]]
def ix35 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def reserve35 : Array (Array ℤ) := #[#[1131],#[1000,0,1000,593,1131,131,513],#[36000,25000,16000,9000,4000,1000,0,1000,4000,9000,16000,25000,36000]]
def group35 : Market := ⟨22,true,fun i z => ((tariff35[ix35[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve35[j]?.getD #[])[s]?).getD 0⟩
def tariff36 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[4140,2208,8,206,0,2200,4400],#[0,2200,4400,4194,5119,2192,260]]
def ix36 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve36 : Array (Array ℤ) := #[#[4400],#[260,2192,4392,4194,4400,2200,0],#[79200,55000,35200,19800,8800,2200,0,2200,8800,19800,35200,55000,79200]]
def group36 : Market := ⟨23,false,fun i z => ((tariff36[ix36[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve36[j]?.getD #[])[s]?).getD 0⟩
def tariff37 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0],#[3727,2200,0,198,0,2196,9026],#[0,2200,5239,4198,4928,2196,669]]
def ix37 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0]
def reserve37 : Array (Array ℤ) := #[#[4396],#[669,2196,4396,4198,4400,2200,0],#[79200,55000,35200,19800,8800,2200,0,2200,8800,19800,35200,55000,79200]]
def group37 : Market := ⟨23,true,fun i z => ((tariff37[ix37[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve37[j]?.getD #[])[s]?).getD 0⟩
def tariff38 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0]]
def ix38 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def reserve38 : Array (Array ℤ) := #[#[800],#[28800,20000,12800,7200,3200,800,0],#[28800,20000,12800,7200,3200,800,0,800,3200,7200,12800,20000,28800]]
def group38 : Market := ⟨24,false,fun i z => ((tariff38[ix38[i.val]?.getD 0]?.getD #[])[z]?).getD 0,fun j s => ((reserve38[j]?.getD #[])[s]?).getD 0⟩
def bookData : Array (Option Market) := #[none,none,none,none,none,none,none,none,none,none,some group0,some group1,some group2,some group3,some group4,some group5,some group6,some group7,some group8,some group9,some group10,some group11,some group12,some group13,some group14,some group15,some group16,some group17,some group18,some group19,some group20,some group21,some group22,some group23,some group24,some group25,some group26,some group27,some group28,some group29,some group30,some group31,some group32,some group33,some group34,some group35,some group36,some group37,some group38,none]
def book : Book := fun d a => (bookData[2*d+(if a then 1 else 0)]?).join
def row : Cell → ℤ := fun i => (#[0,4800,6400,13398,8264,33680,10406,31485,21642,36658,9728,94129,8355,48174,54257,66466,8404,115599,10394,82419,138530,42977,13598,261300,8337,20149,21642,71031,0,128763,0,66466,30036,21596,35917,365400,0,24786,26875,114826,0,369000,0,68179,88412,30830,0,405000,10404] : Array ℤ)[i.val]?.getD 0
def col : Cell → ℤ := fun i => (#[0,139101,91933,79231,91928,137782,230926,139771,67455,35110,26313,35110,67451,137779,91475,35110,9800,4900,9800,35106,92177,79079,26008,4900,0,4900,26262,79334,91289,35106,9800,4900,9800,35102,92030,136637,67162,35102,26000,35102,67158,0,0,136632,91761,78929,91358,136628,0] : Array ℤ)[i.val]?.getD 0
def payAt (j : ℕ) : Bool := safeEntry 100 avail (j/2) (decide (j%2=1)) (book (j/2) (decide (j%2=1)))
def earns (i : Cell) := (avail i).all (fun s => decide ((100:ℤ)*value W i.val*r s.val+totalRent book i s ≤ row i+col s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem covers : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s => !(originalRules 5).all (fun v => permits v i s) || decide (s ∈ avail i)))=true := by decide +kernel
end BoardCell5
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell5
def projectionBank : Array (List ℕ) := #[[0, 1, 2, 3, 4, 5, 6],[5],[6],[0]]
def projectionIndex : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,3,0]
def physicalProjections : ProjectionMenu := fun a i =>
  (projectionBank[projectionIndex[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem actualProjection (a : Bool) (i s : Cell) (h : s∈avail i) :
    component a s∈physicalProjections a i := by
  have H : ∀ (b : Bool) (j : Cell), (avail j).all (fun t =>
    decide (component b t∈physicalProjections b j))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (H a i) s h)
def quickPay (j : ℕ) : Bool := compressedEntry 100 physicalProjections (j/2) (decide (j%2=1)) (book (j/2) (decide (j%2=1)))
theorem originalPay (j : ℕ) (ok : quickPay j=true) : payAt j=true := projectionEntrySound 100 physicalProjections avail actualProjection _ _ _ ok
end BoardCell5
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell5
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment0 : ((List.range 4).map (fun h => h+2)).all quickPay=true := by decide +kernel
theorem payment0 : ((List.range 4).map (fun h => h+2)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment0 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance0 : ((List.finRange 49).filter (fun i => i.val/7=0)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment1 : ((List.range 4).map (fun h => h+6)).all quickPay=true := by decide +kernel
theorem payment1 : ((List.range 4).map (fun h => h+6)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment1 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance1 : ((List.finRange 49).filter (fun i => i.val/7=1)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment2 : ((List.range 4).map (fun h => h+10)).all quickPay=true := by decide +kernel
theorem payment2 : ((List.range 4).map (fun h => h+10)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment2 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance2 : ((List.finRange 49).filter (fun i => i.val/7=2)).all earns=true := by decide +kernel
end BoardCell5
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell5
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment3 : ((List.range 4).map (fun h => h+14)).all quickPay=true := by decide +kernel
theorem payment3 : ((List.range 4).map (fun h => h+14)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment3 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance3 : ((List.finRange 49).filter (fun i => i.val/7=3)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment4 : ((List.range 4).map (fun h => h+18)).all quickPay=true := by decide +kernel
theorem payment4 : ((List.range 4).map (fun h => h+18)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment4 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance4 : ((List.finRange 49).filter (fun i => i.val/7=4)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment5 : ((List.range 4).map (fun h => h+22)).all quickPay=true := by decide +kernel
theorem payment5 : ((List.range 4).map (fun h => h+22)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment5 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance5 : ((List.finRange 49).filter (fun i => i.val/7=5)).all earns=true := by decide +kernel
end BoardCell5
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell5
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment6 : ((List.range 4).map (fun h => h+26)).all quickPay=true := by decide +kernel
theorem payment6 : ((List.range 4).map (fun h => h+26)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment6 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem balance6 : ((List.finRange 49).filter (fun i => i.val/7=6)).all earns=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment7 : ((List.range 4).map (fun h => h+30)).all quickPay=true := by decide +kernel
theorem payment7 : ((List.range 4).map (fun h => h+30)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment7 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment8 : ((List.range 4).map (fun h => h+34)).all quickPay=true := by decide +kernel
theorem payment8 : ((List.range 4).map (fun h => h+34)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment8 k hk))
end BoardCell5
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell5
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment9 : ((List.range 4).map (fun h => h+38)).all quickPay=true := by decide +kernel
theorem payment9 : ((List.range 4).map (fun h => h+38)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment9 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment10 : ((List.range 4).map (fun h => h+42)).all quickPay=true := by decide +kernel
theorem payment10 : ((List.range 4).map (fun h => h+42)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment10 k hk))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem compactPayment11 : ((List.range 4).map (fun h => h+46)).all quickPay=true := by decide +kernel
theorem payment11 : ((List.range 4).map (fun h => h+46)).all payAt=true := List.all_eq_true.mpr (fun k hk => originalPay k (List.all_eq_true.mp compactPayment11 k hk))
end BoardCell5
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
namespace BoardCell5
theorem closes (q : Equiv.Perm Cell) (ok : ∀v∈originalRules 5,livesIn q v) : trueScore q ≤ 57184 := by
  apply trueBoardUpper 100 avail book row col 57184 _ _ _ (by decide) q (directSeatAdmission 5 avail covers q ok)
  · intro d hd a
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    let j := 2*d+(if a then 1 else 0)
    have bounds : 2 ≤ j ∧ j<50 := by cases a <;> simp only [j,Bool.false_eq_true,if_false,if_true] <;> omega
    have actual : payAt j=true := by
      by_cases b0 : j<6
      · apply List.all_eq_true.mp payment0 j
        exact List.mem_map.mpr ⟨j-2,List.mem_range.mpr (by omega),by omega⟩
      by_cases b1 : j<10
      · apply List.all_eq_true.mp payment1 j
        exact List.mem_map.mpr ⟨j-6,List.mem_range.mpr (by omega),by omega⟩
      by_cases b2 : j<14
      · apply List.all_eq_true.mp payment2 j
        exact List.mem_map.mpr ⟨j-10,List.mem_range.mpr (by omega),by omega⟩
      by_cases b3 : j<18
      · apply List.all_eq_true.mp payment3 j
        exact List.mem_map.mpr ⟨j-14,List.mem_range.mpr (by omega),by omega⟩
      by_cases b4 : j<22
      · apply List.all_eq_true.mp payment4 j
        exact List.mem_map.mpr ⟨j-18,List.mem_range.mpr (by omega),by omega⟩
      by_cases b5 : j<26
      · apply List.all_eq_true.mp payment5 j
        exact List.mem_map.mpr ⟨j-22,List.mem_range.mpr (by omega),by omega⟩
      by_cases b6 : j<30
      · apply List.all_eq_true.mp payment6 j
        exact List.mem_map.mpr ⟨j-26,List.mem_range.mpr (by omega),by omega⟩
      by_cases b7 : j<34
      · apply List.all_eq_true.mp payment7 j
        exact List.mem_map.mpr ⟨j-30,List.mem_range.mpr (by omega),by omega⟩
      by_cases b8 : j<38
      · apply List.all_eq_true.mp payment8 j
        exact List.mem_map.mpr ⟨j-34,List.mem_range.mpr (by omega),by omega⟩
      by_cases b9 : j<42
      · apply List.all_eq_true.mp payment9 j
        exact List.mem_map.mpr ⟨j-38,List.mem_range.mpr (by omega),by omega⟩
      by_cases b10 : j<46
      · apply List.all_eq_true.mp payment10 j
        exact List.mem_map.mpr ⟨j-42,List.mem_range.mpr (by omega),by omega⟩
      have b11 : j<50 := bounds.2
      apply List.all_eq_true.mp payment11 j
      exact List.mem_map.mpr ⟨j-46,List.mem_range.mpr (by omega),by omega⟩
    have oddIndex : (2*d+1)/2=d := by omega
    cases a <;> simpa [payAt,j,oddIndex] using actual
  · intro i s hs
    have b : i.val/7 < 7 := by have := i.isLt; omega
    have e : earns i=true := by
      interval_cases h : i.val/7
      · exact List.all_eq_true.mp balance0 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance1 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance2 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance3 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance4 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance5 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
      · exact List.all_eq_true.mp balance6 i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩)
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · decide +kernel
end BoardCell5
end SevenDirectPhysicalPrice

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace SevenDirectPhysicalPrice
theorem wholeNonoppositeDirect : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  apply SevenNonoppositeSmallOrdinary.fromNear
  intro q h k
  obtain ⟨j,ok⟩ := physicalCover q h k
  fin_cases j
  · have H := BoardCell0.closes q ok; omega
  · have H := BoardCell1.closes q ok; omega
  · have H := BoardCell2.closes q ok; omega
  · have H := BoardCell3.closes q ok; omega
  · have H := BoardCell4.closes q ok; omega
  · have H := BoardCell5.closes q ok; omega
end SevenDirectPhysicalPrice

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := SevenDirectPhysicalPrice.wholeNonoppositeDirect
