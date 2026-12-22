import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1

/-! Five forced physical placements on the six-square Delacorte board.
Every board reaching 21,350 can be normalized by a square symmetry to put
36 opposite 18, 30 opposite 24, and 15 on one of two edge sites adjacent to 24.
This leaves just two specific anchored board inequalities, not a proof of their bounds.
One six-entry radial tariff and genuine divisor centroid squares suffice; at most
two board cells are variable in any finite arithmetic invoice. The centered divisor
moment is due to the parent reduction (@thehalvo). The six-square value and an
earlier Lean argument for it appear in Magicalliuning's DelacorteSixExact work.
The geometric inequalities here were obtained independently. -/
open scoped BigOperators
open Finset
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-- The remaining original board inequality when the fixed tile 15 is on row-major seat 24. -/
def H1 : Prop := ∀q : Equiv.Perm (Fin 36), q 35=0 → q 17=35 → q 29=5 → q 23=30 → q 14=24 →
  let x (s:Fin 36) : ℤ := 2*((s.val/6:ℕ):ℤ)-5
  let y (s:Fin 36) : ℤ := 2*((s.val%6:ℕ):ℤ)-5
  let labels (d:ℕ) : Finset (Fin 36) := univ.filter (fun i => d ∣ i.val + 1)
  (∑i : Fin 36, (∑ d ∈ Icc 1 18, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0) *
    ((x (q i))^2 + (y (q i))^2)) -
    (∑d ∈ Icc 1 18, (d.totient:ℤ)*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)) ≤ 85400

/-- The remaining original board inequality when the fixed tile 15 is on row-major seat 31. -/
def H2 : Prop := ∀q : Equiv.Perm (Fin 36), q 35=0 → q 17=35 → q 29=5 → q 23=30 → q 14=31 →
  let x (s:Fin 36) : ℤ := 2*((s.val/6:ℕ):ℤ)-5
  let y (s:Fin 36) : ℤ := 2*((s.val%6:ℕ):ℤ)-5
  let labels (d:ℕ) : Finset (Fin 36) := univ.filter (fun i => d ∣ i.val + 1)
  (∑i : Fin 36, (∑ d ∈ Icc 1 18, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0) *
    ((x (q i))^2 + (y (q i))^2)) -
    (∑d ∈ Icc 1 18, (d.totient:ℤ)*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)) ≤ 85400

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1.H1 := by
 intro first second g inj
 let labels (d : ℕ) : Finset (Fin 36) := univ.filter (fun i => d ∣ i.val + 1)
 let radialWeight (i : (Fin 36)) : ℤ :=
  ∑ d ∈ Icc 1 18, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0
 let X (s : (Fin 36)) : ℤ := 2*((s.val/6:ℕ):ℤ)-5
 let Y (s : (Fin 36)) : ℤ := 2*((s.val%6:ℕ):ℤ)-5
 let radial (q : Equiv.Perm (Fin 36)) (i : (Fin 36)) := (X (q i))^2 + (Y (q i))^2
 let centroid (q : Equiv.Perm (Fin 36)) (d : ℕ) :=
  (d.totient:ℤ)*((∑ i ∈ labels d,X (q i))^2+(∑ i ∈ labels d,Y (q i))^2)
 let funds (q : Equiv.Perm (Fin 36)) : ℤ := (∑ i,radialWeight i*radial q i)-
   ∑ d ∈ Icc 1 18,centroid q d
 let registered (g : (Fin 36) → (Fin 6 × Fin 6)) : ℤ :=
  let x := fun i => 2*((g i).1.val:ℤ)-((6:ℤ)-1)
  let y := fun i => 2*((g i).2.val:ℤ)-((6:ℤ)-1)
  ∑ d ∈ Icc 1 18,
    let s := univ.filter (fun i : (Fin 36) => d ∣ i.val+1)
    (d.totient:ℤ)*((s.card:ℤ)*(∑i∈s,((x i)^2+(y i)^2))-(∑i∈s,x i)^2-(∑i∈s,y i)^2)
 let flat (g : (Fin 36) → (Fin 6 × Fin 6)) (inj : Function.Injective g) : Equiv.Perm (Fin 36) :=
  (Equiv.ofBijective g ⟨inj,(Finite.injective_iff_surjective_of_equiv finProdFinEquiv.symm).mp inj⟩).trans finProdFinEquiv
 have xflat (g : (Fin 36) → (Fin 6 × Fin 6)) (inj : Function.Injective g) (i : (Fin 36)) :
  X (flat g inj i) = 2*((g i).1.val:ℤ)-((6:ℤ)-1) := by
  change 2*((((g i).2.val+6*(g i).1.val)/6:ℕ):ℤ)-5 = _
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 6),Nat.div_eq_of_lt (g i).2.isLt,Nat.zero_add]
  norm_num
 have yflat (g : (Fin 36) → (Fin 6 × Fin 6)) (inj : Function.Injective g) (i : (Fin 36)) :
  Y (flat g inj i) = 2*((g i).2.val:ℤ)-((6:ℤ)-1) := by
  change 2*((((g i).2.val+6*(g i).1.val)%6:ℕ):ℤ)-5 = _
  simp [Nat.add_mod,Nat.mod_eq_of_lt (g i).2.isLt]
 have dissection (q : Equiv.Perm (Fin 36)) :
  (∑ i,radialWeight i*radial q i) =
  ∑ d ∈ Icc 1 18,(d.totient:ℤ)*((labels d).card:ℤ)*(∑ i ∈ labels d,radial q i) := by
  simp only [radialWeight,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  rw [show labels d=univ.filter (fun i => i ∈ labels d) by ext; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ labels d <;> simp [h]
 have authentic (g : (Fin 36) → (Fin 6 × Fin 6)) (inj : Function.Injective g) :
  registered g = funds (flat g inj) := by
  let q := flat g inj
  change registered g = (∑ i,radialWeight i*radial q i) - ∑ d ∈ Icc 1 18,centroid q d
  rw [dissection,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only [registered,labels,centroid,radial]
  simp_rw [show ∀i,X (q i)=2*((g i).1.val:ℤ)-((6:ℤ)-1) from xflat g inj,
           show ∀i,Y (q i)=2*((g i).2.val:ℤ)-((6:ℤ)-1) from yflat g inj]
  ring
 let center (i : Fin 6) : ℤ := 2*(i.val:ℤ)-5
 let flip (b : Bool) : Fin 6 ≃ Fin 6 := if b then Fin.revPerm else Equiv.refl _
 let move (a b sw : Bool) : (Fin 6 × Fin 6) ≃ (Fin 6 × Fin 6) :=
  let h := (flip a).prodCongr (flip b)
  if sw then h.trans (Equiv.prodComm _ _) else h
 let line (d : ℕ) (u : (Fin 36) → ℤ) := ((labels d).card:ℤ)*(∑i∈labels d,(u i)^2)-
  (∑i∈labels d,u i)^2
 have lines (g : (Fin 36) → (Fin 6 × Fin 6)) : registered g =
  ∑d ∈ Icc 1 18,(d.totient:ℤ)*(line d (fun i=>center (g i).1)+line d (fun i=>center (g i).2)) := by
  apply Finset.sum_congr rfl
  intro d _
  simp only [line,labels,registered,center,show (6:ℤ)-1=5 by decide,Finset.sum_add_distrib]
  ring
 have minus (d : ℕ) (u : (Fin 36) → ℤ) : line d (fun i => -u i) = line d u := by
  simp [line,Finset.sum_neg_distrib]
 have rev (i : Fin 6) : center (flip true i)= -center i := by
  change 2*((6-(i.val+1):ℕ):ℤ)-5 = -(2*(i.val:ℤ)-5)
  have := i.isLt
  omega
 have refl (b : Bool) (d : ℕ) (u : (Fin 36) → Fin 6) :
  line d (fun i => center (flip b (u i))) = line d (fun i => center (u i)) := by
  cases b with
  | false => rfl
  | true => simpa only [rev] using minus d (fun i => center (u i))
 have same (a b sw : Bool) (g : (Fin 36) → (Fin 6 × Fin 6)) :
  registered (fun i=>move a b sw (g i)) = registered g := by
  rw [lines,lines]
  apply Finset.sum_congr rfl
  intro d _
  cases sw with
  | false =>
    change _*(line d (fun i=>center (flip a (g i).1))+line d (fun i=>center (flip b (g i).2)))=_
    rw [refl,refl]
  | true =>
    change _*(line d (fun i=>center (flip b (g i).2))+line d (fun i=>center (flip a (g i).1)))=_
    rw [refl,refl,add_comm]
 let seat (p : (Fin 6 × Fin 6)) : (Fin 36) := finProdFinEquiv p
 let R (s:(Fin 36)) : ℤ := (X s)^2+(Y s)^2
 let W (i:(Fin 36)) : ℤ := (#[36,54,60,72,64,90,66,88,84,94,66,120,60,96,104,104,68,126,36,112,90,84,36,136,64,78,84,114,36,146,36,104,90,86,94,156] : Array ℤ)[i.val]?.getD 0
 let tariff (s:(Fin 36)) : ℤ := (#[4144,2288,1536,1536,2288,4144,2288,864,288,288,864,2288,1536,288,0,0,288,1536,1536,288,0,0,288,1536,2288,864,288,288,864,2288,4144,2288,1536,1536,2288,4144] : Array ℤ)[s.val]?.getD 0
 let row (j:Fin 5) (i:(Fin 36)) : ℤ := (((#[#[72,252,312,432,352,804,372,752,648,908,372,1856,312,976,1248,1248,392,2156,72,1520,804,648,72,2656,352,540,648,1588,72,3156,72,1248,804,700,908,3016],#[72,252,312,432,352,804,372,752,648,908,372,1856,312,976,1248,1248,392,2156,72,1520,804,648,72,2656,352,540,648,1588,72,3156,72,1248,804,700,908,3656],#[72,252,312,432,352,804,372,752,648,908,372,1856,312,976,1248,1248,392,2156,72,1520,804,648,72,2656,352,540,648,1588,72,2676,72,1248,804,700,908,3656],#[72,252,312,432,352,804,372,752,648,908,372,1856,312,976,1248,1248,392,2156,72,1520,804,648,72,2336,352,540,648,1588,72,3156,72,1248,804,700,908,3656],#[72,252,312,432,352,804,372,752,648,908,372,1856,312,976,1248,1248,392,2156,72,1520,804,648,72,2656,352,540,648,1588,72,3156,72,1248,804,700,908,3656]] : Array (Array ℤ))[j.val]?.getD #[])[i.val]?).getD 0
 let gap (j:Fin 5) (i s:(Fin 36)) : ℤ := row j i + tariff s - W i * R s
 let bank (j:Fin 5) : ℤ := (∑i:(Fin 36),row j i)+(∑s:(Fin 36),tariff s)
 have weightTable : ∀i:(Fin 36), radialWeight i=W i := by
   dsimp only [radialWeight,labels,W]
   decide +kernel
 have balance (q:Equiv.Perm (Fin 36)) (j:Fin 5) :
  (∑i:(Fin 36),gap j i (q i)) = bank j - ∑i:(Fin 36),radialWeight i*radial q i := by
  have site : (∑i:(Fin 36),tariff (q i))=∑s:(Fin 36),tariff s := Equiv.sum_comp q tariff
  simp only [gap,bank,radial,R,weightTable,Finset.sum_sub_distrib,Finset.sum_add_distrib,site]
 have fineNonneg (q:Equiv.Perm (Fin 36)) (d:ℕ) : 0 ≤ centroid q d := by
  dsimp only [centroid]
  positivity
 have stage0 (q:Equiv.Perm (Fin 36))  (bad : R (q 35) ≠ 50) : funds q ≤ 85268 := by
  have allowed : ∀i s:(Fin 36), (i=35 → R s ≠ 50) → 0 ≤ gap 0 i s := by
    dsimp only [gap,row,tariff,W,R,X,Y]
    decide +kernel
  have nn (i:(Fin 36)) : 0 ≤ gap 0 i (q i) := by
    apply allowed
    rintro rfl
    exact bad
  have money : bank 0 = 85268 := by
    dsimp only [bank,row,tariff]
    decide +kernel
  have bal := balance q 0
  rw [money] at bal
  have paid : 0 ≤ ∑i:(Fin 36),gap 0 i (q i) := Finset.sum_nonneg (fun i _ => nn i)
  have deductions : 0 ≤ ∑ d ∈ Icc 1 18, centroid q d := Finset.sum_nonneg (fun d _ => fineNonneg q d)
  change (∑i:(Fin 36),radialWeight i * radial q i) - ∑d ∈ Icc 1 18,centroid q d ≤ _
  omega
 have stage1 (q:Equiv.Perm (Fin 36)) (h36 : q 35 = 0) (bad : q 17 ≠ 35) : funds q ≤ 85396 := by
  have allowed : ∀i s:(Fin 36), 0 ≤ gap 1 i s := by
    dsimp only [gap,row,tariff,W,R,X,Y]
    decide +kernel
  have nn (i:(Fin 36)) : 0 ≤ gap 1 i (q i) := allowed i _
  have money : bank 1 = 85908 := by
    dsimp only [bank,row,tariff]
    decide +kernel
  have bal := balance q 1
  rw [money] at bal
  have invoice12 : 200 ≤ (gap 1 11 (q 11) + (gap 1 23 (q 23))) + centroid q 12 := by
    have h : ∀ a b : (Fin 36), 200 ≤ (gap 1 11 a + (gap 1 23 b)) + 4 * ((X a + (X b + (X 0)))^2 + (Y a + (Y b + (Y 0)))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 12 = ({11,23,35} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 12 = 4 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (11:(Fin 36)) ∉ ({23,35} : Finset (Fin 36))), Finset.sum_insert (by decide : (23:(Fin 36)) ∉ ({35} : Finset (Fin 36))), Finset.sum_singleton, h36] using h (q 11) (q 23)
  have invoice13 : 48 ≤ (gap 1 12 (q 12) + (gap 1 25 (q 25))) + centroid q 13 := by
    have h : ∀ a b : (Fin 36), 48 ≤ (gap 1 12 a + (gap 1 25 b)) + 12 * ((X a + (X b))^2 + (Y a + (Y b))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 13 = ({12,25} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 13 = 12 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (12:(Fin 36)) ∉ ({25} : Finset (Fin 36))), Finset.sum_singleton] using h (q 12) (q 25)
  have invoice15 : 32 ≤ (gap 1 14 (q 14) + (gap 1 29 (q 29))) + centroid q 15 := by
    have h : ∀ a b : (Fin 36), 32 ≤ (gap 1 14 a + (gap 1 29 b)) + 8 * ((X a + (X b))^2 + (Y a + (Y b))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 15 = ({14,29} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 15 = 8 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (14:(Fin 36)) ∉ ({29} : Finset (Fin 36))), Finset.sum_singleton] using h (q 14) (q 29)
  have invoice17 : 48 ≤ (gap 1 16 (q 16) + (gap 1 33 (q 33))) + centroid q 17 := by
    have h : ∀ a b : (Fin 36), 48 ≤ (gap 1 16 a + (gap 1 33 b)) + 16 * ((X a + (X b))^2 + (Y a + (Y b))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 17 = ({16,33} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 17 = 16 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (16:(Fin 36)) ∉ ({33} : Finset (Fin 36))), Finset.sum_singleton] using h (q 16) (q 33)
  have invoice18 : 184 ≤ (gap 1 17 (q 17)) + centroid q 18 := by
    have h : ∀ a : (Fin 36), a ≠ 35 → 184 ≤ (gap 1 17 a) + 6 * ((X a + (X 0))^2 + (Y a + (Y 0))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 18 = ({17,35} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 18 = 6 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (17:(Fin 36)) ∉ ({35} : Finset (Fin 36))), Finset.sum_singleton, h36] using h (q 17) bad
  have unpack_rows (f:(Fin 36) → ℤ) : (∑i ∈ ({11,12,14,16,17,23,25,29,33} : Finset (Fin 36)), f i) = f 11 + (f 12 + (f 14 + (f 16 + (f 17 + (f 23 + (f 25 + (f 29 + (f 33)))))))) := by
    simp only [Finset.sum_insert (by decide : (11:(Fin 36)) ∉ ({12,14,16,17,23,25,29,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (12:(Fin 36)) ∉ ({14,16,17,23,25,29,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (14:(Fin 36)) ∉ ({16,17,23,25,29,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (16:(Fin 36)) ∉ ({17,23,25,29,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (17:(Fin 36)) ∉ ({23,25,29,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (23:(Fin 36)) ∉ ({25,29,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (25:(Fin 36)) ∉ ({29,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (29:(Fin 36)) ∉ ({33} : Finset (Fin 36))), Finset.sum_singleton]
  have unpack_fines (f:ℕ → ℤ) : (∑i ∈ ({12,13,15,17,18} : Finset ℕ), f i) = f 12 + (f 13 + (f 15 + (f 17 + (f 18)))) := by
    simp only [Finset.sum_insert (by decide : (12:ℕ) ∉ ({13,15,17,18} : Finset ℕ)), Finset.sum_insert (by decide : (13:ℕ) ∉ ({15,17,18} : Finset ℕ)), Finset.sum_insert (by decide : (15:ℕ) ∉ ({17,18} : Finset ℕ)), Finset.sum_insert (by decide : (17:ℕ) ∉ ({18} : Finset ℕ)), Finset.sum_singleton]
  have paid := Finset.sum_le_univ_sum_of_nonneg (s:=({11,12,14,16,17,23,25,29,33}:Finset (Fin 36))) nn
  rw [unpack_rows] at paid
  have deductions := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=centroid q) (show ({12,13,15,17,18}:Finset ℕ) ⊆ Icc 1 18 by decide)
    (fun d _ _ => fineNonneg q d)
  rw [unpack_fines] at deductions
  change (∑i:(Fin 36),radialWeight i * radial q i) - ∑d ∈ Icc 1 18,centroid q d ≤ _
  omega
 have stage2 (q:Equiv.Perm (Fin 36)) (h36 : q 35 = 0) (h18 : q 17 = 35) (bad : R (q 29) ≠ 50) : funds q ≤ 85380 := by
  have allowed : ∀i s:(Fin 36), (i=29 → R s ≠ 50) → 0 ≤ gap 2 i s := by
    dsimp only [gap,row,tariff,W,R,X,Y]
    decide +kernel
  have nn (i:(Fin 36)) : 0 ≤ gap 2 i (q i) := by
    apply allowed
    rintro rfl
    exact bad
  have money : bank 2 = 85428 := by
    dsimp only [bank,row,tariff]
    decide +kernel
  have bal := balance q 2
  rw [money] at bal
  have invoice13 : 48 ≤ (gap 2 12 (q 12) + (gap 2 25 (q 25))) + centroid q 13 := by
    have h : ∀ a b : (Fin 36), 48 ≤ (gap 2 12 a + (gap 2 25 b)) + 12 * ((X a + (X b))^2 + (Y a + (Y b))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 13 = ({12,25} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 13 = 12 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (12:(Fin 36)) ∉ ({25} : Finset (Fin 36))), Finset.sum_singleton] using h (q 12) (q 25)
  have unpack_rows (f:(Fin 36) → ℤ) : (∑i ∈ ({12,25} : Finset (Fin 36)), f i) = f 12 + (f 25) := by
    simp only [Finset.sum_insert (by decide : (12:(Fin 36)) ∉ ({25} : Finset (Fin 36))), Finset.sum_singleton]
  have unpack_fines (f:ℕ → ℤ) : (∑i ∈ ({13} : Finset ℕ), f i) = f 13 := by
    simp only [Finset.sum_singleton]
  have paid := Finset.sum_le_univ_sum_of_nonneg (s:=({12,25}:Finset (Fin 36))) nn
  rw [unpack_rows] at paid
  have deductions := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=centroid q) (show ({13}:Finset ℕ) ⊆ Icc 1 18 by decide)
    (fun d _ _ => fineNonneg q d)
  rw [unpack_fines] at deductions
  change (∑i:(Fin 36),radialWeight i * radial q i) - ∑d ∈ Icc 1 18,centroid q d ≤ _
  omega
 have stage3 (q:Equiv.Perm (Fin 36)) (h36 : q 35 = 0) (h18 : q 17 = 35) (h30 : q 29 = 5) (bad : R (q 23) ≠ 50) : funds q ≤ 85356 := by
  have allowed : ∀i s:(Fin 36), (i=23 → R s ≠ 50) → 0 ≤ gap 3 i s := by
    dsimp only [gap,row,tariff,W,R,X,Y]
    decide +kernel
  have nn (i:(Fin 36)) : 0 ≤ gap 3 i (q i) := by
    apply allowed
    rintro rfl
    exact bad
  have money : bank 3 = 85588 := by
    dsimp only [bank,row,tariff]
    decide +kernel
  have bal := balance q 3
  rw [money] at bal
  have invoice12 : 136 ≤ (gap 3 11 (q 11) + (gap 3 23 (q 23))) + centroid q 12 := by
    have h : ∀ a b : (Fin 36), R b ≠ 50 → 136 ≤ (gap 3 11 a + (gap 3 23 b)) + 4 * ((X a + (X b + (X 0)))^2 + (Y a + (Y b + (Y 0)))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 12 = ({11,23,35} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 12 = 4 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (11:(Fin 36)) ∉ ({23,35} : Finset (Fin 36))), Finset.sum_insert (by decide : (23:(Fin 36)) ∉ ({35} : Finset (Fin 36))), Finset.sum_singleton, h36] using h (q 11) (q 23) bad
  have invoice13 : 48 ≤ (gap 3 12 (q 12) + (gap 3 25 (q 25))) + centroid q 13 := by
    have h : ∀ a b : (Fin 36), 48 ≤ (gap 3 12 a + (gap 3 25 b)) + 12 * ((X a + (X b))^2 + (Y a + (Y b))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 13 = ({12,25} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 13 = 12 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (12:(Fin 36)) ∉ ({25} : Finset (Fin 36))), Finset.sum_singleton] using h (q 12) (q 25)
  have invoice17 : 48 ≤ (gap 3 16 (q 16) + (gap 3 33 (q 33))) + centroid q 17 := by
    have h : ∀ a b : (Fin 36), 48 ≤ (gap 3 16 a + (gap 3 33 b)) + 16 * ((X a + (X b))^2 + (Y a + (Y b))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 17 = ({16,33} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 17 = 16 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (16:(Fin 36)) ∉ ({33} : Finset (Fin 36))), Finset.sum_singleton] using h (q 16) (q 33)
  have unpack_rows (f:(Fin 36) → ℤ) : (∑i ∈ ({11,12,16,23,25,33} : Finset (Fin 36)), f i) = f 11 + (f 12 + (f 16 + (f 23 + (f 25 + (f 33))))) := by
    simp only [Finset.sum_insert (by decide : (11:(Fin 36)) ∉ ({12,16,23,25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (12:(Fin 36)) ∉ ({16,23,25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (16:(Fin 36)) ∉ ({23,25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (23:(Fin 36)) ∉ ({25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (25:(Fin 36)) ∉ ({33} : Finset (Fin 36))), Finset.sum_singleton]
  have unpack_fines (f:ℕ → ℤ) : (∑i ∈ ({12,13,17} : Finset ℕ), f i) = f 12 + (f 13 + (f 17)) := by
    simp only [Finset.sum_insert (by decide : (12:ℕ) ∉ ({13,17} : Finset ℕ)), Finset.sum_insert (by decide : (13:ℕ) ∉ ({17} : Finset ℕ)), Finset.sum_singleton]
  have paid := Finset.sum_le_univ_sum_of_nonneg (s:=({11,12,16,23,25,33}:Finset (Fin 36))) nn
  rw [unpack_rows] at paid
  have deductions := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=centroid q) (show ({12,13,17}:Finset ℕ) ⊆ Icc 1 18 by decide)
    (fun d _ _ => fineNonneg q d)
  rw [unpack_fines] at deductions
  change (∑i:(Fin 36),radialWeight i * radial q i) - ∑d ∈ Icc 1 18,centroid q d ≤ _
  omega
 have stage4 (q:Equiv.Perm (Fin 36)) (h36 : q 35 = 0) (h18 : q 17 = 35) (h30 : q 29 = 5) (h24 : q 23 = 30) (badA : q 14 ≠ 24) (badB : q 14 ≠ 31) : funds q ≤ 85380 := by
  have allowed : ∀i s:(Fin 36), 0 ≤ gap 4 i s := by
    dsimp only [gap,row,tariff,W,R,X,Y]
    decide +kernel
  have nn (i:(Fin 36)) : 0 ≤ gap 4 i (q i) := allowed i _
  have money : bank 4 = 85908 := by
    dsimp only [bank,row,tariff]
    decide +kernel
  have bal := balance q 4
  rw [money] at bal
  have invoice10 : 40 ≤ (gap 4 9 (q 9) + (gap 4 19 (q 19))) + centroid q 10 := by
    have h : ∀ a b : (Fin 36), 40 ≤ (gap 4 9 a + (gap 4 19 b)) + 4 * ((X a + (X b + (X 5)))^2 + (Y a + (Y b + (Y 5)))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 10 = ({9,19,29} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 10 = 4 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (9:(Fin 36)) ∉ ({19,29} : Finset (Fin 36))), Finset.sum_insert (by decide : (19:(Fin 36)) ∉ ({29} : Finset (Fin 36))), Finset.sum_singleton, h30] using h (q 9) (q 19)
  have invoice12 : 200 ≤ (gap 4 11 (q 11)) + centroid q 12 := by
    have h : ∀ a : (Fin 36), 200 ≤ (gap 4 11 a) + 4 * ((X a + (X 30 + (X 0)))^2 + (Y a + (Y 30 + (Y 0)))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 12 = ({11,23,35} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 12 = 4 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (11:(Fin 36)) ∉ ({23,35} : Finset (Fin 36))), Finset.sum_insert (by decide : (23:(Fin 36)) ∉ ({35} : Finset (Fin 36))), Finset.sum_singleton, h24, h36] using h (q 11)
  have invoice13 : 48 ≤ (gap 4 12 (q 12) + (gap 4 25 (q 25))) + centroid q 13 := by
    have h : ∀ a b : (Fin 36), 48 ≤ (gap 4 12 a + (gap 4 25 b)) + 12 * ((X a + (X b))^2 + (Y a + (Y b))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 13 = ({12,25} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 13 = 12 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (12:(Fin 36)) ∉ ({25} : Finset (Fin 36))), Finset.sum_singleton] using h (q 12) (q 25)
  have invoice15 : 192 ≤ (gap 4 14 (q 14)) + centroid q 15 := by
    have h : ∀ a : (Fin 36), a ≠ 24 → a ≠ 31 → 192 ≤ (gap 4 14 a) + 8 * ((X a + (X 5))^2 + (Y a + (Y 5))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 15 = ({14,29} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 15 = 8 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (14:(Fin 36)) ∉ ({29} : Finset (Fin 36))), Finset.sum_singleton, h30] using h (q 14) badA badB
  have invoice17 : 48 ≤ (gap 4 16 (q 16) + (gap 4 33 (q 33))) + centroid q 17 := by
    have h : ∀ a b : (Fin 36), 48 ≤ (gap 4 16 a + (gap 4 33 b)) + 16 * ((X a + (X b))^2 + (Y a + (Y b))^2) := by
      dsimp only [gap,row,tariff,W,R,X,Y]
      decide +kernel
    have members : labels 17 = ({16,33} : Finset (Fin 36)) := by
      dsimp only [labels]
      decide +kernel
    have tot : Nat.totient 17 = 16 := by decide
    simpa only [centroid, members, tot, Nat.cast_ofNat, Finset.sum_insert (by decide : (16:(Fin 36)) ∉ ({33} : Finset (Fin 36))), Finset.sum_singleton] using h (q 16) (q 33)
  have unpack_rows (f:(Fin 36) → ℤ) : (∑i ∈ ({9,11,12,14,16,19,25,33} : Finset (Fin 36)), f i) = f 9 + (f 11 + (f 12 + (f 14 + (f 16 + (f 19 + (f 25 + (f 33))))))) := by
    simp only [Finset.sum_insert (by decide : (9:(Fin 36)) ∉ ({11,12,14,16,19,25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (11:(Fin 36)) ∉ ({12,14,16,19,25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (12:(Fin 36)) ∉ ({14,16,19,25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (14:(Fin 36)) ∉ ({16,19,25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (16:(Fin 36)) ∉ ({19,25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (19:(Fin 36)) ∉ ({25,33} : Finset (Fin 36))), Finset.sum_insert (by decide : (25:(Fin 36)) ∉ ({33} : Finset (Fin 36))), Finset.sum_singleton]
  have unpack_fines (f:ℕ → ℤ) : (∑i ∈ ({10,12,13,15,17} : Finset ℕ), f i) = f 10 + (f 12 + (f 13 + (f 15 + (f 17)))) := by
    simp only [Finset.sum_insert (by decide : (10:ℕ) ∉ ({12,13,15,17} : Finset ℕ)), Finset.sum_insert (by decide : (12:ℕ) ∉ ({13,15,17} : Finset ℕ)), Finset.sum_insert (by decide : (13:ℕ) ∉ ({15,17} : Finset ℕ)), Finset.sum_insert (by decide : (15:ℕ) ∉ ({17} : Finset ℕ)), Finset.sum_singleton]
  have paid := Finset.sum_le_univ_sum_of_nonneg (s:=({9,11,12,14,16,19,25,33}:Finset (Fin 36))) nn
  rw [unpack_rows] at paid
  have deductions := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=centroid q) (show ({10,12,13,15,17}:Finset ℕ) ⊆ Icc 1 18 by decide)
    (fun d _ _ => fineNonneg q d)
  rw [unpack_fines] at deductions
  change (∑i:(Fin 36),radialWeight i * radial q i) - ∑d ∈ Icc 1 18,centroid q d ≤ _
  omega
 have originAction : ∀ c:(Fin 6 × Fin 6), R (seat c)=50 →
  ∃a b sw:Bool, seat (move a b sw c)=0 := by
   dsimp only [R,X,Y,seat,move,flip]
   decide +kernel
 have adjacentAction : ∀ c:(Fin 6 × Fin 6), R (seat c)=50 → seat c≠0 → seat c≠35 →
  ∃sw:Bool, seat (move false false sw c)=5 := by
   dsimp only [R,X,Y,seat,move,flip]
   decide +kernel
 have keepZero : ∀st:Bool, ∀c:(Fin 6 × Fin 6), seat c=0 → seat (move false false st c)=0 := by
   dsimp only [R,X,Y,seat,move,flip]
   decide +kernel
 have keepLast : ∀st:Bool, ∀c:(Fin 6 × Fin 6), seat c=35 → seat (move false false st c)=35 := by
   dsimp only [R,X,Y,seat,move,flip]
   decide +kernel
 have lastCorner : ∀s:(Fin 36), R s=50 → s≠0 → s≠35 → s≠5 → s=30 := by
   dsimp only [R,X,Y,seat,move,flip]
   decide +kernel
 change registered g ≤ 85400
 by_contra nb
 have high : 85400 < registered g := by omega
 let q0 := flat g inj
 have hi0 : 85400 < funds q0 := high.trans_eq (authentic g inj)
 have c36 : R (q0 35)=50 := by
   by_contra no
   have z := stage0 q0 no
   omega
 obtain ⟨a,b,t,z36⟩ := originAction (g 35) c36
 let h : (Fin 36) → (Fin 6 × Fin 6) := fun i=>move a b t (g i)
 have hj : Function.Injective h := (move a b t).injective.comp inj
 let q := flat h hj
 have p36 : q 35=0 := z36
 have hEq : registered h = registered g := same a b t g
 have hi : 85400 < funds q := (high.trans_eq hEq.symm).trans_eq (authentic h hj)
 have p18 : q 17=35 := by
   by_contra no
   have z:=stage1 q p36 no
   omega
 have c30 : R (q 29)=50 := by
   by_contra no
   have z:=stage2 q p36 p18 no
   omega
 have n0 : q 29≠0 := fun e => (by decide : (29:(Fin 36))≠35) (q.injective (e.trans p36.symm))
 have n35 : q 29≠35 := fun e => (by decide : (29:(Fin 36))≠17) (q.injective (e.trans p18.symm))
 obtain ⟨v,z30⟩:=adjacentAction (h 29) c30 n0 n35
 let k : (Fin 36) → (Fin 6 × Fin 6) := fun i=>move false false v (h i)
 have kj : Function.Injective k := (move false false v).injective.comp hj
 let r := flat k kj
 have a36 : r 35=0 := keepZero v _ p36
 have a18 : r 17=35 := keepLast v _ p18
 have a30 : r 29=5 := z30
 have kEq : registered k=registered h := same false false v h
 have ri : 85400 < funds r := ((high.trans_eq hEq.symm).trans_eq kEq.symm).trans_eq (authentic k kj)
 have c24 : R (r 23)=50 := by
   by_contra no
   have z:=stage3 r a36 a18 a30 no
   omega
 have a24 := lastCorner (r 23) c24
   (fun e => (by decide : (23:(Fin 36))≠35) (r.injective (e.trans a36.symm)))
   (fun e => (by decide : (23:(Fin 36))≠17) (r.injective (e.trans a18.symm)))
   (fun e => (by decide : (23:(Fin 36))≠29) (r.injective (e.trans a30.symm)))
 by_cases e : r 14=24
 · exact (not_le_of_gt ri) (first r a36 a18 a30 a24 e)
 by_cases f : r 14=31
 · exact (not_le_of_gt ri) (second r a36 a18 a30 a24 f)
 have z:=stage4 r a36 a18 a30 a24 e f
 omega
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H1_R1
