import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1

/-! Upper bound 21,350 for the full six-square Delacorte placement problem.
The first section normalizes high-scoring boards by genuine square symmetries.
The second independently covers the remaining boards by an explicit tree
of physical chair choices and integer centroid bounds. Each proposed removed
chair is checked against the actual signed tile and seat accounts.
The centered divisor identity is due to the parent reduction (@thehalvo).
The six-square value and a different Lean argument appear in Magicalliuning's
DelacorteSixExact work. The prices and geometric certificate here are independent. -/
open scoped BigOperators
open Finset
namespace CompleteSixPhysicalLayouts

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
end CompleteSixPhysicalLayouts

namespace SixPhysicalPriceReplay
open scoped BigOperators
open Finset
abbrev Cell := Fin 36
abbrev Box := Cell → Finset Cell
def row (x : Cell) : ℕ := x.val / 6
def col (x : Cell) : ℕ := x.val % 6
def center (a : Cell → ℕ) (s : Cell) : ℤ := 2 * (a s : ℤ) - 5
def members (d : ℕ) : Finset Cell :=
  univ.filter (fun i : Cell => d ∣ i.val + 1)
def registered (q : Equiv.Perm Cell) : ℤ :=
  ∑ d ∈ Icc 1 18, (d.totient : ℤ) *
    (((members d).card : ℤ) *
       (∑ i ∈ members d, ((center row (q i))^2 + (center col (q i))^2)) -
      (∑ i ∈ members d, center row (q i))^2 -
      (∑ i ∈ members d, center col (q i))^2)
def fits (b : Box) (q : Equiv.Perm Cell) : Prop := ∀ i, q i ∈ b i
def pin (b : Box) (i s : Cell) : Box := fun j =>
  if j = i then (b j).filter (fun t => t = s) else (b j).erase s

theorem actualPin (b : Box) (q : Equiv.Perm Cell) (valid : fits b q)
    (i : Cell) : fits (pin b i (q i)) q := by
 intro j
 by_cases eq : j = i
 · subst j
   rw [pin, if_pos rfl]
   exact Finset.mem_filter.mpr ⟨valid i,rfl⟩
 · rw [pin, if_neg eq]
   exact Finset.mem_erase.mpr ⟨fun h => eq (q.injective h),valid j⟩

def safe (b : Box) : Prop := ∀ q : Equiv.Perm Cell, fits b q → registered q ≤ 85400
def square (m n : ℕ) : ℤ := (2 * (n : ℤ) - 5 * (m : ℤ))^2
def lowest (m : ℕ) (v : Finset ℕ) : ℤ :=
  if h : v.Nonempty then (v.image (square m)).min' (h.image (square m)) else 0

theorem lowest_le (m n : ℕ) (v : Finset ℕ) (hn : n ∈ v) :
    lowest m v ≤ square m n := by
 rw [lowest,dif_pos (show v.Nonempty from ⟨n,hn⟩)]
 exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨n,hn,rfl⟩)

theorem actualCenteredSum (a : Cell → ℕ) (q : Equiv.Perm Cell) (ls : List Cell) :
    (ls.map (fun i => center a (q i))).sum =
      2 * ((ls.map (fun i => a (q i))).sum : ℤ) - 5 * (ls.length : ℤ) := by
 induction ls with
 | nil => simp
 | cons i rest ih =>
   change center a (q i) + (rest.map (fun j=>center a (q j))).sum =
     2*((a (q i)+(rest.map (fun j=>a (q j))).sum : ℕ):ℤ)-5*((rest.length+1 : ℕ):ℤ)
   rw [ih]
   simp only [Nat.cast_add,Nat.cast_one,center]
   ring

def radial (s : Cell) : ℤ := (center row s)^2 + (center col s)^2
def wt (i : Cell) : ℤ := ∑ d ∈ Icc 1 18,
 if i ∈ members d then (d.totient : ℤ) * ((members d).card : ℤ) else 0
def cost (q : Equiv.Perm Cell) (d : ℕ) : ℤ :=
 (d.totient : ℤ) * ((∑ i ∈ members d, center row (q i))^2 +
                      (∑ i ∈ members d, center col (q i))^2)
theorem physicalEnergy (q : Equiv.Perm Cell) : registered q =
 (∑ i : Cell,wt i * radial (q i)) - ∑ d ∈ Icc 1 18,cost q d := by
 have first : (∑ i : Cell,wt i * radial (q i)) =
     ∑ d ∈ Icc 1 18, (d.totient : ℤ) * ((members d).card : ℤ) *
                        (∑ i ∈ members d, radial (q i)) := by
   simp only [wt,Finset.sum_mul]
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro d hd
   calc
    _ = ∑ i : Cell,if i ∈ members d then (d.totient : ℤ)*((members d).card : ℤ)*radial (q i) else 0 := by
       apply Finset.sum_congr rfl
       intro i _
       by_cases h : i ∈ members d <;> simp [h]
    _ = ∑ i ∈ univ.filter (fun i : Cell=>i∈members d),
             (d.totient : ℤ)*((members d).card : ℤ)*radial (q i) := by rw [Finset.sum_filter]
    _ = _ := by simp [Finset.mul_sum]
 rw [first,← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro d hd
 dsimp only [registered,radial,cost]
 ring

def multipleList (d : ℕ) : List Cell := (List.finRange 36).filter (fun i => d ∣ i.val + 1)
theorem genuineList (d : ℕ) : (multipleList d).toFinset = members d := by
 ext i;simp [multipleList,members]
theorem genuineNodup (d : ℕ) : (multipleList d).Nodup :=
 (List.nodup_finRange 36).filter _

theorem coordinateTotalBound (a : Cell → ℕ) (bound : ∀ s,a s < 6)
 (q : Equiv.Perm Cell) (ls : List Cell) :
 (ls.map (fun i=>a (q i))).sum ≤ 5*ls.length := by
 induction ls with
 | nil => simp
 | cons i rest ih =>
   simp only [List.map_cons,List.sum_cons,List.length_cons]
   have hh:=bound (q i)
   omega
def seatSet0 : Array (List Cell) := #[[],[0],[2],[3],[1,4],[5],[6],[1,6],[7,10],[11],[12],[17],[3,17],[2,3,17],[3,4,17],[2,3,4,17]]
def seatSet1 : Array (List Cell) := #[[18],[12,18],[2,12,18],[1,2,12,18],[19],[8,13,19],[9,14,15,20,21],[8,9,13,14,15,19,20,21],[8,9,13,16,19,22],[3,11,23],[12,23],[3,4,17,23],[2,3,4,17,23],[2,3,4,11,17,23],[2,3,4,12,17,23],[24]]
def seatSet2 : Array (List Cell) := #[[6,24],[7,10,25],[13,26],[19,26],[13,19,26],[8,13,19,26],[8,9,13,19,26],[8,9,13,14,15,19,20,21,26],[8,9,13,14,15,16,19,20,21,26],[13,16,19,22,26],[16,27],[22,27],[8,9,22,27],[19,22,27],[9,19,22,27],[8,9,13,19,22,27]]
def seatSet3 : Array (List Cell) := #[[8,9,13,16,19,22,27],[16,26,27],[9,16,26,27],[19,26,27],[13,19,26,27],[22,26,27],[9,16,22,26,27],[8,9,13,19,22,26,27],[8,9,16,19,22,26,27],[13,16,19,22,26,27],[8,9,13,16,19,22,26,27],[8,9,13,14,15,16,19,20,21,22,26,27],[13,16,19,22,25,26,27],[8,9,13,16,19,22,25,26,27],[10,28],[25,28]]
def seatSet4 : Array (List Cell) := #[[10,25,28],[7,10,25,28],[2,3,7,10,25,28],[2,3,7,10,17,23,25,28],[7,10,25,26,27,28],[7,10,19,25,26,27,28],[7,10,13,19,25,26,27,28],[7,8,9,10,13,16,19,22,25,26,27,28],[2,3,7,8,9,10,13,16,17,19,22,25,26,27,28],[2,3,7,8,9,10,13,16,17,19,22,23,25,26,27,28],[29],[3,29],[1,6,29],[11,29],[30],[31]]
def seatSet5 : Array (List Cell) := #[[1,31],[4,29,31],[1,4,29,31],[4,6,29,31],[1,4,6,29,31],[32],[2,32],[2,3,17,18,32],[2,3,12,23,32],[2,3,11,17,23,32],[2,3,17,18,23,32],[2,3,12,17,18,23,32],[2,3,29,32],[33],[3,12,33],[3,17,33]]
def seatSet6 : Array (List Cell) := #[[2,3,17,23,33],[1,17,23,29,33],[32,33],[12,32,33],[3,12,32,33],[2,3,12,32,33],[2,3,12,17,32,33],[12,18,32,33],[2,3,12,23,32,33],[17,23,32,33],[2,3,12,17,23,32,33],[1,2,3,4,11,12,17,23,32,33],[2,12,17,18,23,32,33],[2,3,12,17,18,23,32,33],[1,2,3,12,17,18,23,32,33],[2,3,7,12,17,18,23,32,33]]
def seatSet7 : Array (List Cell) := #[[2,3,7,10,12,17,18,23,32,33],[1,2,3,4,12,17,18,23,24,32,33],[2,3,12,17,18,23,25,32,33],[2,3,7,10,12,17,18,23,28,32,33],[1,2,3,4,7,10,12,17,18,23,28,32,33],[2,3,12,17,23,25,28,32,33],[2,3,12,17,18,23,25,28,32,33],[2,3,7,12,17,18,23,25,28,32,33],[2,3,7,10,12,17,18,23,25,28,32,33],[2,3,4,7,10,12,17,18,23,25,28,32,33],[2,3,7,8,9,10,12,13,16,17,18,19,22,23,25,26,27,28,32,33],[1,2,3,4,12,17,23,29,32,33],[1,2,3,4,11,12,17,23,29,32,33],[1,2,3,4,6,11,12,17,18,23,24,29,32,33],[1,2,3,6,7,10,12,17,18,23,25,28,29,32,33],[2,3,4,7,10,12,17,18,23,24,25,28,29,32,33]]
def seatSet8 : Array (List Cell) := #[[34],[1,6,34],[6,24,34],[1,6,11,24,34],[1,4,6,11,24,34],[29,34],[4,29,34],[1,6,29,34],[1,4,6,29,34],[1,6,24,29,34],[1,4,6,24,29,34],[1,6,11,24,29,34],[1,4,6,11,24,29,34],[1,2,3,4,6,11,17,23,24,29,34],[31,34],[4,31,34]]
def seatSet9 : Array (List Cell) := #[[1,4,31,34],[6,31,34],[1,6,31,34],[1,4,6,31,34],[29,31,34],[1,4,29,31,34],[1,4,6,29,31,34],[1,4,6,11,29,31,34],[1,4,6,18,29,31,34],[1,2,4,6,11,23,29,31,34],[1,6,11,24,32,34],[1,6,29,32,34],[1,6,24,29,32,34],[1,6,11,24,29,32,34],[1,2,3,4,6,11,12,17,23,29,32,33,34],[1,4,6,11,17,23,24,29,32,33,34]]
def seatSet10 : Array (List Cell) := #[[6,12,18,23,24,29,32,33,34],[1,2,3,4,11,12,17,18,23,24,29,32,33,34],[1,2,3,4,6,11,12,17,18,23,24,29,32,33,34],[1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,33,34],[1,6,12,18,31,32,33,34],[1,2,3,4,6,11,12,17,18,23,29,31,32,33,34],[1,2,3,4,6,7,10,11,12,17,18,23,25,28,29,31,32,33,34],[1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34],[35]]
def seatSets : Array (Array (List Cell)) := #[seatSet0,seatSet1,seatSet2,seatSet3,seatSet4,seatSet5,seatSet6,seatSet7,seatSet8,seatSet9,seatSet10]
def realCashRow0 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-3360,0,0,0,0,-3360,-6720,-3360,0,0,-3360,0,-3360,0,0,0,3360,0,0,0,0,0,3360,0,0,0,0,0,6720,0,-3360,0,0,6720,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0],#[0,-6720,-3360,0,3360,0,-6720,-3360,0,0,0,3360,-3360,0,0,0,0,0,-3360,0,0,0,0,0,0,0,0,0,6720,3360,0,0,0,0,3360,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,3360,0,0,0,0,0,0,0,0],#[0,-10080,0,0,0,0,-10080,0,0,0,-20160,-23520,0,0,0,0,0,0,0,0,0,-10080,0,0,0,0,0,0,-20160,-10080,0,10080,0,0,10080,0],#[0,0,0,0,0,0,0,0,0,0,0,23520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-10080,0,0,-10080,0,10080,0,0,0,0,-23520,0,0,10080,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,10080,0,0,0,0,10080,0],#[0,0,0,0,0,0,0,0,0,0,0,33600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,13440,3360,3360,13440,0,16800,0,0,0,0,13440,3360,-10080,-10080,0,0,3360,3360,-10080,-10080,0,0,3360,0,0,0,0,0,13440,0,16800,3360,3360,16800,0],#[0,0,26880,40320,57120,0,0,3360,3360,16800,43680,70560,0,0,0,3360,30240,67200,0,0,0,3360,30240,53760,0,3360,3360,3360,16800,30240,0,0,0,0,0,0],#[0,13440,0,0,13440,0,13440,0,0,0,0,13440,0,-13440,-13440,0,0,0,0,-13440,-13440,0,0,0,0,0,0,0,0,13440,0,13440,0,0,13440,0]]
def realCashRow1 : Array (Array ℤ) := #[#[0,0,26880,40320,53760,0,0,0,0,13440,40320,67200,0,0,0,0,26880,67200,0,0,0,0,26880,53760,0,0,0,0,13440,26880,0,0,0,0,0,0],#[0,325920,245280,178080,124320,0,393120,299040,218400,151200,97440,57120,379680,285600,204960,137760,84000,43680,379680,285600,204960,137760,84000,43680,0,299040,218400,151200,97440,57120,0,325920,245280,178080,124320,0],#[0,0,0,0,0,0,0,0,20160,20160,0,0,0,20160,0,0,20160,0,0,20160,0,0,20160,0,0,0,20160,20160,0,0,0,0,0,0,-164640,0],#[0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,144480,0],#[0,20160,0,0,0,0,0,0,-20160,-20160,0,20160,0,-20160,0,0,-20160,0,0,-20160,0,0,-20160,0,0,0,-20160,-20160,0,0,0,0,0,0,0,0],#[0,10080,0,0,10080,0,10080,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,10080,0,0,10080,0],#[0,-10080,0,0,-10080,0,-10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,-10080,0,0,-10080,0],#[0,2688,0,0,26880,0,-13440,0,0,0,0,26880,0,0,0,0,0,0,-24192,-10752,0,0,0,0,0,-24192,-10752,0,0,2688,0,-37632,-24192,0,-13440,0],#[0,0,0,13440,0,0,0,0,0,0,13440,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,13440,0,0,37632,0,-2688,0,0,0,0,37632,0,0,0,0,0,0,-13440,0,0,0,0,0,0,-13440,0,0,0,13440,0,-26880,-13440,0,-2688,0],#[0,0,0,13440,0,0,0,0,0,10752,24192,0,0,0,0,0,10752,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,23520,0,0,0,0,0,33600,26880,26880,33600,0,6720,26880,0,0,26880,0,0,26880,0,0,26880,0,0,33600,26880,26880,33600,0,0,0,6720,6720,-77280,0]]
def realCashRow2 : Array (Array ℤ) := #[#[0,0,0,0,6720,0,6720,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,6720,0,0,84000,0],#[0,-6720,-6720,-6720,-6720,0,-6720,-33600,-26880,-26880,-33600,-6720,0,-26880,0,0,-26880,0,0,-26880,0,0,-26880,-6720,0,-33600,-26880,-26880,-33600,-6720,0,-6720,0,0,-23520,0],#[0,0,-305760,-305760,0,0,0,-567840,-789600,-789600,-567840,0,-305760,-789600,-910560,-910560,-789600,-305760,-305760,-789600,-910560,-910560,-789600,-305760,0,-567840,-789600,-789600,-567840,0,0,0,-305760,-305760,0,0],#[940800,1016400,1041600,1112160,1058400,1288560,1066800,1290912,1223040,1328880,1066800,1653120,1021440,1360800,1485120,1490496,1048320,2646000,940800,1585920,1288560,1223040,940800,2815680,1058400,1157520,1223040,1638000,940800,3066000,940800,1479744,1288560,1251600,1342320,3276000],#[0,-10080,0,1440,960,0,-16800,-13440,-3360,0,0,0,-13440,-10080,0,0,0,0,-16320,-12960,-2880,0,0,0,-19680,-16320,-6240,0,0,0,0,0,-2880,0,6720,0],#[0,-6720,-3360,0,0,0,0,-3360,0,0,0,19680,0,0,0,0,6240,16320,0,0,0,0,3360,13440,0,0,0,0,6720,16800,0,0,-1440,0,3360,0],#[0,0,0,2880,6240,0,0,0,0,3360,9600,0,0,0,0,2880,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0],#[0,-10080,0,1440,0,0,-10080,0,0,0,0,-10080,-13440,-3360,0,0,0,-1440,-16320,-6240,0,0,0,-4320,-6240,0,-9120,-7680,0,5760,0,0,-19200,-17760,-7680,0],#[0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2400,0,0,0,0,0,0,0],#[0,7680,17760,19200,10080,0,-5760,-4320,7680,9120,0,6240,4320,0,0,0,0,16320,1440,0,0,0,0,13440,10080,0,0,0,0,10080,0,0,-1440,0,10080,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6240,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,12480,12960,13440,25440,0,16800,0,0,0,0,8160,3360,0,-960,-960,0,10560,3360,-960,-14400,-14400,-960,8640,3360,-960,-14400,-14400,-960,8160,0,0,-960,-960,12480,0]]
def realCashRow3 : Array (Array ℤ) := #[#[0,31200,44160,52800,54240,0,0,16800,25920,25920,39360,58080,0,3360,0,0,12480,28800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,29760,0,0,42720,0,17760,0,0,0,0,25440,4320,0,0,0,0,0,4320,0,0,0,0,0,17760,0,0,0,0,25440,0,0,0,0,13440,0],#[0,0,58080,80640,51360,0,0,17760,31200,40320,53760,55200,0,4320,13440,13440,26880,53760,0,4320,0,0,13440,40320,0,4320,0,0,13440,0,0,0,0,0,0,0],#[0,325920,245280,178080,124320,0,393120,299040,218400,151200,97440,57120,379680,285600,204960,137760,84000,43680,379680,285600,204960,137760,84000,43680,393120,299040,218400,151200,97440,57120,0,0,245280,178080,124320,0],#[0,20160,0,0,0,0,0,0,20160,20160,0,0,0,20160,0,0,20160,0,0,20160,0,0,20160,0,0,0,19680,20160,0,0,0,0,-480,0,-195360,0],#[0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,175200,0],#[0,20160,0,480,0,0,0,0,-20160,-19680,0,0,0,-20160,0,0,-20160,0,0,-20160,0,0,-20160,0,0,0,-20160,-20160,0,0,0,0,0,0,-20160,0],#[0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4320,0,0,10080,0,-1440,0,0,0,0,-5760,0,0,0,0,0,0,480,0,0,0,0,0,10080,0,0,0,-4320,5760,0,0,480,0,0,0],#[0,0,0,-480,5760,0,-5760,4320,0,0,0,-10080,0,0,0,0,0,-480,0,0,0,0,0,0,5760,0,0,0,0,1440,0,0,0,0,-4320,0],#[0,13440,0,0,50880,0,-13440,0,0,0,0,35040,0,0,0,0,0,0,-20160,-6720,0,0,0,0,-33600,-36000,-22560,0,0,14880,0,0,-36000,0,-12000,0],#[0,0,0,0,0,0,0,0,0,13440,21600,0,0,0,0,0,8160,0,0,0,0,0,0,0,0,0,0,0,1440,0,0,0,0,0,0,0]]
def realCashRow4 : Array (Array ℤ) := #[#[0,12000,0,0,49440,0,-14880,-1440,0,0,0,33600,-1440,0,0,0,0,0,-21600,-8160,0,0,0,0,-35040,-37440,-24000,0,0,13440,0,0,-37440,0,-13440,0],#[0,0,0,0,0,0,0,0,0,13440,20160,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,2880,0,17280,0,0,34080,29760,26880,26880,29760,26880,7200,26880,0,0,26880,0,0,26880,0,0,26880,12480,0,29760,26880,26880,29760,0,0,0,2400,2880,-108000,0],#[0,0,0,0,44160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2880,0,0,0,0,2880,0,0,0,0,110880,0],#[0,-2880,-2880,-2400,-2880,0,-2880,-29760,-26880,-26880,-29760,-2880,-12480,-26880,0,0,-26880,0,0,-26880,0,0,-26880,-7200,-26880,-29760,-26880,-26880,-29760,-34080,0,0,-17280,0,-2880,0],#[0,-16320,-332640,-333120,-29280,0,-4320,-594720,-820320,-820320,-594720,-12000,-323040,-820320,-941280,-941280,-820320,-330240,-321120,-820320,-941280,-941280,-820320,-328320,-4320,-594720,-818880,-820320,-594720,-12000,0,0,-318240,-318720,0,0],#[971520,1047120,1074240,1139040,1089120,1317360,1103040,1314960,1251840,1346160,1101120,1652640,1052160,1376880,1481280,1492560,1079040,2646000,971520,1585920,1308960,1243440,971520,2814000,1089120,1184400,1234080,1638240,971520,3070800,971520,1494000,1310880,1274640,1358400,3276000],#[0,-40320,-43680,-13440,0,0,-47040,0,0,0,0,36960,-43680,0,0,0,0,0,-43680,0,0,0,0,0,0,0,0,0,0,36960,0,-40320,-30240,-13440,0,0],#[0,0,13440,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,40320,0,0,0,0,0,40320,0,0,0,0,0,0,0,0,0,0,10080,0],#[0,0,0,0,0,0,0,0,0,0,0,47040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47040,0,0,0,0,0,0],#[0,0,0,0,-20160,0,0,0,0,0,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-115920,0,0,-142800,0,-102480,0,0,0,0,-156240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-129360,0,-89040,0,0,-115920,0]]
def realCashRow5 : Array (Array ℤ) := #[#[0,142800,95760,0,115920,0,156240,0,0,0,0,102480,0,0,0,0,0,0,0,0,0,0,0,109200,0,0,0,0,0,129360,0,169680,0,0,142800,0],#[0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,10080,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,10080,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,16800,0,0,0,0,16800,0,0,0,0,0,16800,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,16800,16800,16800,16800,0],#[0,26880,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,13440,0],#[0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,8400,8400,8400,8400,0,0,8400,0,0,8400,0,0,8400,0,0,8400,0,0,-11760,8400,8400,8400,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0]]
def realCashRow6 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,57120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57120,0,0,0,0,0,0],#[0,0,0,0,0,0,0,134400,174720,174720,154560,0,0,174720,0,0,174720,0,0,174720,0,0,174720,0,0,154560,174720,174720,154560,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-154560,-154560,0,0,0,-154560,-174720,-174720,-154560,0,-154560,-174720,0,0,-174720,-154560,-154560,-174720,0,0,-174720,-154560,0,-154560,-174720,-174720,-154560,0,0,0,-174720,-154560,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0],#[0,0,-6720,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,10080,0,0],#[0,0,16800,10080,0,0,0,0,0,0,0,20160,16800,0,0,0,0,40320,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,26880,0,-13440,0,0,0,0,40320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,-26880,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,13440,0,26880,0,-13440,0,0,0,0,40320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,-26880,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow7 : Array (Array ℤ) := #[#[0,0,-283920,-283920,0,0,0,-230160,-216720,-216720,-230160,0,-283920,-216720,0,0,-216720,-283920,-283920,-216720,0,0,-216720,-283920,0,-230160,-216720,-216720,-230160,0,0,0,-283920,-283920,0,0],#[0,0,47040,47040,0,0,0,0,0,0,0,0,47040,0,0,0,0,47040,47040,0,0,0,0,47040,0,0,0,0,0,0,0,0,47040,47040,0,0],#[0,210000,236880,236880,210000,0,210000,230160,0,0,230160,210000,236880,0,0,0,0,236880,236880,0,0,0,0,236880,0,230160,0,0,230160,210000,0,210000,236880,236880,210000,0],#[0,47040,0,0,47040,0,47040,0,0,0,0,47040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47040,0,47040,0,0,47040,0],#[0,1342320,1026480,1026480,1342320,0,1342320,744240,502320,502320,744240,1342320,1026480,502320,381360,381360,502320,1026480,1026480,502320,381360,381360,502320,1026480,0,744240,502320,502320,744240,1342320,0,1342320,1026480,1026480,1342320,0],#[-351120,-275520,-250320,-199920,-233520,0,-225120,-65520,-109200,-16800,-233520,267120,-425040,28560,1485120,258720,0,2646000,-351120,257040,-43680,-109200,-351120,2856000,-233520,0,-109200,285600,-351120,3066000,-351120,0,-43680,-324240,0,3276000],#[0,-48384,-38304,-21504,0,0,-55104,0,0,0,0,28896,-51744,0,0,0,0,0,-51744,0,0,0,0,0,-55104,0,0,0,0,28896,0,0,-38304,-21504,0,0],#[0,0,0,0,2016,0,0,0,0,0,0,0,0,0,0,0,0,32256,0,0,0,0,0,32256,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,55104,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55104,0,0,0,0,0,0],#[0,0,-223104,-243264,-260064,0,0,0,0,0,0,-260064,0,0,0,0,0,-243264,0,0,0,0,0,-243264,0,0,0,0,0,0,0,0,0,0,0,0],#[0,13440,-30912,-23520,-43680,0,23520,0,0,0,0,-33600,0,0,0,0,0,-26880,0,0,0,0,0,-26880,47040,0,0,0,0,-10080,0,0,0,0,0,0],#[0,0,27552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow8 : Array (Array ℤ) := #[#[0,266784,222432,229824,209664,0,276864,0,0,0,0,219744,0,0,0,0,0,226464,0,0,0,0,0,209664,300384,0,0,0,0,243264,0,0,0,0,253344,0],#[0,0,27552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,117264,117264,0,0,0,103824,0,0,117264,0,103824,0,0,0,0,117264,103824,0,0,0,0,117264,0,0,0,0,0,0,0,0,103824,103824,0,0],#[0,0,-103824,-103824,-93744,0,0,-97104,0,0,-83664,0,-117264,0,0,0,0,-103824,-117264,0,0,0,0,-103824,0,-117264,0,0,-103824,0,0,0,-117264,-117264,0,0],#[0,0,0,0,0,0,16800,0,0,0,0,0,30240,0,0,0,0,0,30240,0,0,0,0,32928,16800,0,0,0,0,19488,0,0,19488,19488,6048,0],#[0,0,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,26880,0,0,0,0,26880,0,0,0,0,26880,0],#[0,10752,0,0,0,0,-2688,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2688,0,0,0,0,0,0,0,0,0,-13440,0],#[0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,0,0,0,0,0,0,0,0,0],#[0,0,8400,8400,0,0,0,-5040,0,0,8400,0,-5040,0,0,0,0,8400,-5040,0,0,0,0,8400,0,-5040,0,0,-5040,0,0,0,-5040,-5040,0,0],#[0,0,13440,13440,13440,0,0,0,0,0,0,13440,0,0,0,0,0,13440,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,-298704,-265104,-265104,-298704,0,0,-265104,0,0,-265104,0,0,-265104,0,0,-265104,0,0,-298704,-265104,-265104,-298704,0,0,0,0,0,0,0]]
def realCashRow9 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,13440,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,13440,0,0,0,0,0,0,0],#[0,0,278544,278544,0,0,0,285264,258384,258384,285264,0,265104,258384,0,0,258384,278544,265104,258384,0,0,258384,278544,0,285264,258384,258384,285264,0,0,0,265104,265104,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,20160,0,0],#[0,8064,18144,-1344,6048,0,0,0,0,0,0,-10752,10080,0,0,0,0,-672,1344,0,0,0,0,7392,8064,0,0,0,0,-2688,0,0,1344,-1344,-10752,0],#[0,0,0,40992,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,10752,0,0,8736,0,2688,0,0,0,0,-8064,0,0,0,0,0,0,0,0,0,0,0,0,10752,0,0,0,0,0,0,0,0,0,-8064,0],#[0,132048,145488,138096,195216,0,108528,0,0,0,0,168336,0,0,0,0,0,141456,0,0,0,0,0,158256,85008,0,0,0,0,144816,0,0,0,0,121296,0],#[0,0,0,47712,0,0,0,0,0,0,0,0,0,0,0,0,0,40320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-121296,-107856,-115248,-58128,0,-144816,0,0,0,0,-85008,0,0,0,0,0,-111888,0,0,0,0,0,-95088,-168336,0,0,0,0,-108528,0,0,0,0,-132048,0],#[0,0,-278544,-278544,0,0,0,-238224,-231504,-231504,-238224,0,-291984,-231504,0,0,-231504,-278544,-291984,-231504,0,0,-231504,-278544,0,-238224,-231504,-231504,-238224,0,0,0,-291984,-291984,0,0],#[0,0,33600,33600,0,0,0,0,13440,13440,0,0,33600,0,0,0,13440,33600,33600,0,0,0,13440,33600,0,0,0,0,0,0,0,0,33600,33600,0,0],#[0,0,258384,258384,234864,0,0,238224,0,0,238224,0,244944,0,0,0,0,258384,244944,0,0,0,0,258384,215376,238224,0,0,238224,218064,0,0,244944,244944,0,0]]
def realCashRow10 : Array (Array ℤ) := #[#[0,0,0,0,30240,0,0,0,0,0,0,0,13440,0,0,0,0,0,13440,0,0,0,0,0,49728,0,0,0,0,47040,0,0,13440,13440,0,0],#[0,1339632,1021104,1021104,1333584,0,1353072,752304,517104,517104,752304,1350384,1034544,517104,396144,396144,517104,1021104,1034544,517104,396144,396144,517104,1021104,1353072,752304,517104,517104,752304,1350384,0,0,1034544,1034544,1363824,0],#[-365904,-290304,-265104,-207984,-248304,0,-234528,183120,-221088,-27552,-239904,250992,0,20496,1485120,0,0,2646000,-365904,248976,-43680,-112224,-365904,2856000,-248304,-447888,0,274848,-365904,3066000,-365904,0,-51744,-340368,0,3276000],#[0,0,0,0,0,0,0,0,3360,3360,0,0,0,3360,0,0,3360,0,0,3360,0,0,3360,0,0,0,3360,3360,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,53760,0,0,26880,0,67200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40320,0,80640,0,0,53760,0],#[0,-26880,0,0,-53760,0,-13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-40320,0,0,0,0,-26880,0],#[0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,16800,0,0],#[0,0,8400,8400,0,0,0,8400,0,0,8400,0,8400,0,0,0,0,8400,8400,0,0,0,0,8400,0,8400,0,0,8400,0,0,0,8400,8400,0,0],#[0,0,0,0,0,0,0,0,-804720,-804720,0,0,0,-804720,0,0,-804720,0,0,-804720,0,0,-804720,0,0,0,-804720,-804720,0,0,0,0,0,0,0,0]]
def realCashRow11 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,824880,206640,206640,824880,0,0,804720,0,0,804720,0,0,804720,0,0,804720,0,0,824880,804720,804720,824880,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,598080,598080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-26880,0,0,0,0,-40320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,-53760,0,0,-26880,0],#[0,26880,0,0,53760,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40320,0,0,0,0,26880,0],#[0,0,0,0,0,0,0,749280,164640,164640,749280,0,0,164640,0,0,164640,0,0,164640,0,0,164640,0,0,749280,164640,164640,749280,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,557760,557760,0,0,0,557760,0,0,557760,0,0,557760,0,0,557760,0,0,0,557760,557760,0,0,0,0,0,0,0,0],#[0,0,-695520,-695520,0,0,0,-749280,0,0,-749280,0,-695520,0,0,0,0,-695520,-695520,0,0,0,0,-695520,0,-749280,0,0,-749280,0,0,0,-695520,-695520,0,0],#[0,315840,0,0,315840,0,315840,-235200,120960,120960,-235200,315840,0,120960,0,0,120960,0,0,120960,0,0,120960,0,0,-235200,120960,120960,-235200,315840,0,315840,0,0,315840,0],#[30240,105840,131040,779520,144480,979440,156240,960960,917280,1009680,156240,1340640,935760,1055040,1485120,1142400,0,2646000,30240,1283520,982800,908880,30240,2856000,147840,0,917280,1312080,30240,3066000,30240,1169280,982800,1634640,1026480,3276000],#[0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0]]
def realCashRow12 : Array (Array ℤ) := #[#[0,-13440,-13440,-13440,-13440,0,0,0,0,0,0,0,-13440,0,0,0,0,-13440,0,0,0,0,0,-13440,0,0,0,0,0,0,0,0,0,0,0,0],#[0,914928,996240,0,0,0,0,0,0,0,0,0,982800,0,0,0,0,0,982800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,71232,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,-979440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-979440,0,0,0,0,0,0],#[0,0,0,-1102752,-1122912,0,0,0,0,0,0,0,0,0,0,0,0,-1102752,0,0,0,0,0,-1082592,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1102752,0,0,1062432,0,1129632,0,0,0,0,1109472,0,0,0,0,0,0,0,0,0,0,0,0,1176672,0,0,0,0,1156512,0,0,0,0,1169952,0],#[0,-40320,0,0,-60480,0,-26880,0,0,0,0,-47040,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,26880,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-16128,0,0,0,0,0,-16128,0,0,0,0,0,0,0,0,0,0,0,0,0,-16128,-16128,0,0],#[0,0,0,0,0,0,0,4032,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,16128,16128,0,0,0,0,0,0,0,0,0,0,0,0,0,16128,0,0,0,0,0,16128,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1210272,-1210272,0,0],#[0,0,0,0,0,0,1227072,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1227072,0,0,0,0,0,0,0,0,0,1334592,0]]
def realCashRow13 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10752,0,0,0,0,0,0,0,0,0,0],#[0,0,5712,8400,0,0,0,-7728,0,0,0,0,-7728,0,0,0,0,8400,-5040,0,0,0,0,5712,0,-7728,0,0,-7728,0,0,0,-7728,-7728,0,0],#[0,2688,13440,16128,0,0,0,0,0,0,0,0,0,0,0,0,0,16128,2688,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,20160,20160,0,0,0,20160,0,0,20160,0,0,0,0,0,0,20160,0,0,0,0,0,20160,0,20160,0,0,20160,0,0,0,0,0,0,0],#[0,997920,0,0,1060416,0,1018080,0,0,0,0,1080576,0,0,0,0,0,1056384,0,0,0,0,0,1056384,1026144,0,0,0,0,1088640,0,0,1056384,1053696,1108800,0],#[0,0,0,0,28224,0,0,0,0,0,0,0,0,0,0,0,0,34272,0,0,0,0,0,42336,0,0,0,0,0,0,0,0,0,32928,0,0],#[0,-1108800,0,0,-1046304,0,-1088640,0,0,0,0,-1026144,0,0,0,0,0,0,0,0,0,0,0,0,-1080576,0,0,0,0,-1018080,0,0,0,0,-997920,0],#[0,12096,0,0,122976,0,0,0,0,0,0,96096,0,0,0,0,0,0,0,0,0,0,0,0,-47040,0,0,0,0,49056,0,0,0,0,50400,0],#[0,-50400,0,0,40320,0,-49056,0,0,0,0,47040,0,0,0,0,0,0,0,0,0,0,0,0,-96096,0,0,0,0,0,0,0,0,0,-12096,0],#[0,0,0,0,30240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,796320,0,0,796320,0,0,800352,0,0,0,0,0,800352,0,0,0,0,0,796320,800352,800352,796320,0,0,0,0,0,0,0],#[0,0,-773472,-773472,0,0,0,-796320,0,0,-796320,0,0,0,0,0,0,-773472,0,0,0,0,0,-773472,0,-796320,0,0,-796320,0,0,0,0,0,0,0]]
def realCashRow14 : Array (Array ℤ) := #[#[0,370272,-13440,-16128,299712,0,355488,-282240,-514752,-514752,-282240,279552,0,-514752,-635712,-635712,-514752,-16128,0,-514752,-635712,-635712,-514752,-13440,355488,-282240,-514752,-514752,-282240,279552,0,0,0,0,264768,0],#[665952,741552,766752,826560,783552,0,797328,2079840,933408,2236752,791952,2356368,766752,0,1485120,0,0,2646000,665952,0,990864,925008,665952,2856000,783552,851760,917280,2363760,665952,3066000,665952,1205568,982800,1728720,1047984,3276000],#[0,3360,3360,3360,3360,0,0,0,0,0,0,3360,3360,0,0,0,0,3360,0,0,0,0,0,3360,0,0,0,0,0,3360,0,0,3360,3360,0,0],#[0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0],#[0,0,8400,8400,0,0,0,0,0,0,0,0,8400,0,0,0,0,8400,8400,0,0,0,0,8400,0,0,0,0,0,0,0,0,8400,8400,0,0],#[0,0,0,0,0,0,0,0,20160,20160,0,0,0,20160,0,0,20160,0,0,20160,0,0,20160,0,0,0,20160,20160,0,0,0,0,0,0,0,0],#[0,-1298640,0,0,-1298640,0,-1312080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1298640,0,-1312080,0,0,-1312080,0],#[0,1312080,0,0,1312080,0,1298640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1312080,0,1298640,0,0,1298640,0],#[0,-26880,0,0,0,0,-53760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,-67200,0,0,-40320,0],#[0,40320,0,0,67200,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53760,0,0,0,0,26880,0],#[0,0,53760,53760,0,0,0,0,0,0,0,0,53760,0,0,0,0,53760,53760,0,0,0,0,53760,0,0,0,0,0,0,0,0,53760,53760,0,0],#[0,315840,0,0,315840,0,329280,-288960,231840,231840,-288960,315840,0,231840,110880,110880,231840,0,0,231840,110880,110880,231840,0,0,-288960,231840,231840,-288960,315840,0,329280,0,0,329280,0]]
def realCashRow15 : Array (Array ℤ) := #[#[-80640,-5040,20160,833280,36960,979440,45360,960960,917280,1009680,45360,1340640,0,2353680,1485120,1142400,803040,2646000,-80640,1270080,982800,917280,-80640,2856000,36960,878640,917280,0,-80640,3066000,-80640,1155840,974400,939120,1023120,3276000],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,3360,0,0],#[0,0,-30240,0,0,0,0,0,0,0,0,0,-43680,0,0,0,0,0,-43680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,-21840,0,0,0,0,0,-21840,0,0,0,0,0,0,-21840,-21840,0,0,0,0,0,0,0,0],#[0,6720,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,6720,0,0,-6720,0,0,0],#[0,0,13440,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0],#[0,6720,0,0,13440,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,6720,0,0,0,0,0,0],#[0,0,13440,13440,13440,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,-119280,-139440,0,0,0,0,0,0,0,0,0,0,0,0,-119280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,132720,0,0,0,0,146160,0,0,0,0,115920,0,0,0,0,0,0,0,0,0,0,0,0,166320,0,0,0,0,136080,0,0,0,0,149520,0],#[0,-3360,0,0,0,0,10080,0,0,0,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,30240,0,0,0,0,0,0,0,0,0,13440,0],#[0,0,109200,109200,0,0,0,0,0,0,0,0,95760,0,0,0,0,109200,95760,0,0,0,0,109200,0,0,0,0,0,0,0,0,95760,95760,0,0]]
def realCashRow16 : Array (Array ℤ) := #[#[0,0,-95760,-95760,0,0,0,0,0,0,0,0,-109200,0,0,0,0,-95760,-109200,0,0,0,0,-95760,0,0,0,0,0,0,0,0,-109200,-109200,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,16800,0,0],#[0,0,0,0,0,0,0,0,104160,104160,0,0,0,104160,0,0,104160,0,0,104160,0,0,104160,0,0,90720,104160,104160,0,0,0,0,0,0,0,0],#[0,0,-95760,-95760,0,0,0,-109200,0,0,0,0,-109200,0,0,0,0,-95760,-109200,0,0,0,0,-95760,0,-109200,0,0,-109200,0,0,0,-109200,-109200,0,0],#[0,-292320,0,0,0,0,-272160,0,0,0,0,-295680,0,0,0,0,0,0,0,0,0,0,0,0,-265440,0,0,0,0,-288960,0,0,-275520,0,-268800,0],#[0,268800,0,0,285600,0,288960,0,0,0,0,265440,0,0,0,0,0,0,0,0,0,0,0,0,295680,0,0,0,0,272160,0,0,0,0,292320,0],#[0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,-20160,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,6720,0,0,0,0,0,0,6720,6720,0,0,0,0,0,0,0,0],#[0,0,20160,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1352400,1013040,1013040,1328880,0,1338960,744240,509040,509040,744240,1349040,1026480,509040,388080,388080,509040,1013040,1026480,509040,388080,388080,509040,1013040,1338960,744240,509040,509040,744240,1349040,0,0,1026480,1026480,1335600,0],#[-357840,-282240,-257040,-199920,-240240,0,-210000,67200,-204960,-20160,-336000,260400,-277200,304080,1485120,0,-230160,2646000,-357840,260400,-43680,0,-357840,2856000,-240240,-154560,0,0,-357840,3066000,-357840,136080,-43680,-94080,0,3276000],#[0,-102480,0,0,-129360,0,-89040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-115920,0,-75600,0,0,-102480,0]]
def realCashRow17 : Array (Array ℤ) := #[#[0,129360,0,0,102480,0,142800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,115920,0,156240,0,0,129360,0],#[0,0,-381360,-381360,0,0,0,0,0,0,0,0,-381360,0,0,0,0,-381360,-381360,0,0,0,0,-381360,0,0,0,0,0,0,0,0,-381360,-381360,0,0],#[0,0,381360,381360,0,0,0,0,0,0,0,0,381360,0,0,0,0,381360,381360,0,0,0,0,381360,0,0,0,0,0,0,0,0,381360,381360,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-272160,0,0,0,0,0,-272160,0,0,0,0,0,0,0,0,0,0,0,0,0,-272160,-272160,0,0],#[0,0,0,0,0,0,288960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,288960,0,0,288960,0],#[0,0,324240,324240,0,0,0,0,0,0,0,0,324240,0,0,0,0,324240,324240,0,0,0,0,324240,0,0,0,0,0,0,0,0,324240,324240,0,0],#[0,0,-315840,-315840,0,0,0,0,0,0,0,0,-315840,0,0,0,0,-315840,-315840,0,0,0,0,-315840,0,0,0,0,0,0,0,0,-315840,-315840,0,0],#[0,0,0,0,0,0,0,0,100800,100800,0,0,0,100800,0,0,100800,0,0,100800,0,0,100800,0,0,0,100800,100800,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,-80640,0,0,-80640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-80640,0,0,-80640,0,0,0,0,0,0,0],#[0,0,0,0,0,0,-13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,0,-13440,0],#[0,13440,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0],#[0,1614480,1298640,1298640,1614480,0,1627920,0,151200,151200,0,1614480,1298640,151200,30240,30240,151200,1298640,1298640,151200,30240,30240,151200,1298640,0,0,151200,151200,0,1614480,0,1627920,1298640,1298640,1627920,0]]
def realCashRow18 : Array (Array ℤ) := #[#[0,75600,100800,544320,114240,-319200,126000,-337680,0,0,126000,42000,0,-243600,1485120,0,514080,2646000,0,-317520,-315840,-705600,0,2856000,117600,670320,-762720,0,0,3066000,0,-299040,0,650160,-272160,3276000],#[0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,6720,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,26880,0,0,0,0,33600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,6720,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,-6720,0],#[0,20160,0,0,0,0,18480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,8400,0,0,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,-11760,0,0,0,0,-18480,0],#[0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0],#[0,0,67200,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-52080,0,0,0,0,-53760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-68880,0,0,0,0,-60480,0,0,-70560,0,-60480,0],#[0,0,73920,73920,0,0,0,0,0,0,0,0,63840,0,0,0,0,67200,57120,0,0,0,0,67200,0,0,0,0,0,0,0,0,57120,57120,0,0]]
def realCashRow19 : Array (Array ℤ) := #[#[0,8400,0,0,8400,0,-1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8400,0,0,0,0,0,0,0,0,0,-8400,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0,0,-6720,0,0,0,0,0,-6720,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,13440,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,87360,0,0,0,0,100800,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60480,0,0,0,0,0,0,0,0,0,0,0],#[0,-73920,0,0,0,0,-60480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0],#[0,0,95760,95760,0,0,0,0,0,0,0,0,85680,0,0,0,0,89040,78960,0,0,0,0,89040,0,0,0,0,0,0,0,0,78960,78960,0,0],#[0,0,-78960,-78960,0,0,0,0,0,0,0,0,-89040,0,0,0,0,-78960,-89040,0,0,0,0,-85680,0,0,0,0,0,0,0,0,-95760,-95760,0,0],#[0,0,0,0,0,0,0,0,94080,87360,0,0,0,87360,0,0,87360,0,0,87360,0,0,87360,0,0,77280,87360,87360,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-78960,-78960,0,0,0,-89040,0,0,0,0,-89040,0,0,0,0,-85680,-95760,0,0,0,0,-85680,0,-95760,0,0,-95760,0,0,0,-95760,-95760,0,0],#[0,0,16800,16800,0,0,0,0,0,0,0,0,6720,0,0,0,0,10080,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow20 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,57120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,-246960,-246960,0,0,0,-246960,0,0,-246960,0,0,-246960,0,0,-246960,0,0,0,-246960,-246960,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,267120,0,0,267120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,267120,0,0,267120,0,0,0,0,0,0,0],#[0,5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,206640,0,0,105840,0,186480,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,89040,0,0,0,0,0,0,0,0,0,0,0],#[0,-186480,0,0,-95760,0,-206640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-115920,0,0,0,0,0,0,0,0,0,-5040,0],#[0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,166320,0,0,0,0,139440,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,120960,0,0,0,0,0,0,0,0,0,0,0],#[0,-139440,0,0,0,0,-166320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-45360,0,0,0,0,0,0,0,0,0,-26880,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,3360,0,0,0,0,0,0,3360,3360,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,23520,23520,0,0,0,0,0,0,0,0,0,0,0,0,0,23520,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow21 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1417920,996240,996240,1312080,0,1424640,730800,498960,498960,730800,0,1006320,498960,378000,378000,498960,1002960,1013040,498960,378000,378000,498960,1002960,1438080,730800,498960,498960,730800,1224720,0,0,1013040,1013040,1244880,0],#[-347760,-272160,-246960,-186480,-230160,-33600,-221760,-42000,-174720,-3360,-309120,1656480,0,0,1485120,0,-216720,2646000,-347760,171360,-87360,0,-347760,2856000,-230160,-408240,0,403200,-347760,3066000,-347760,272160,-30240,-80640,30240,3276000],#[0,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,3360,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,26880,0,0,0,0,30240,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0,0,0,0,0,0,0,0,0],#[0,20160,0,0,0,0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,-6720,0],#[0,0,0,0,0,0,30240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,8400,0,0,0,0,11760,0,0,0,0,-11760,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,-18480,0],#[0,0,16800,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-70560,0,0,0,0,-87360,0,0,0,0,-80640,0,0,0,0,0,0,0,0,0,0,0,0,-87360,0,0,0,0,0,0,0,-94080,0,-87360,0]]
def realCashRow22 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,82320,82320,0,0,0,0,0,0,0,0,65520,0,0,0,0,75600,65520,0,0,0,0,78960,0,0,0,0,0,0,0,0,65520,65520,0,0],#[0,16800,0,0,26880,0,10080,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0],#[0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,0,0,0,-3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,73920,0,0,0,0,47040,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,67200,0,0,0,0,0,0,0,0,0,73920,0],#[0,-47040,0,0,0,0,-20160,0,0,0,0,-40320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-47040,0],#[0,0,204960,204960,0,0,0,0,0,0,0,0,191520,0,0,0,0,201600,191520,0,0,0,0,204960,0,0,0,0,0,0,0,0,191520,191520,0,0],#[0,0,-191520,-191520,0,0,0,0,0,0,0,0,-204960,0,0,0,0,-191520,-201600,0,0,0,0,-191520,0,0,0,0,0,0,0,0,-204960,-204960,0,0],#[0,0,0,0,0,0,0,0,199920,199920,0,0,0,199920,0,0,199920,0,0,199920,0,0,199920,0,0,186480,199920,199920,0,0,0,0,0,0,0,0],#[0,0,-191520,-191520,0,0,0,-204960,0,0,0,0,-201600,0,0,0,0,-191520,-204960,0,0,0,0,-191520,0,-204960,0,0,-204960,0,0,0,-204960,-204960,0,0],#[0,0,13440,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow23 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57120,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,-352800,-352800,0,0,0,-352800,0,0,-352800,0,0,-352800,0,0,-352800,0,0,0,-352800,-352800,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,372960,0,0,372960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,372960,0,0,372960,0,0,0,0,0,0,0],#[0,171360,0,0,0,0,191520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,181440,0,0,0,0,0,0,0,57120,0,0,0],#[0,-16800,0,0,-161280,0,20160,0,0,0,0,-181440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-171360,0],#[0,114240,0,0,0,0,141120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,120960,0,0,0,0,0,0,0,0,0,-47040,0],#[0,47040,0,0,0,0,20160,0,0,0,0,-120960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-114240,0],#[0,0,0,0,0,0,53760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1270080,1108800,1108800,1424640,0,1266720,840000,604800,604800,840000,1451520,1122240,604800,483840,483840,604800,1112160,1122240,604800,483840,483840,604800,1108800,1276800,840000,604800,604800,840000,0,0,0,1122240,1122240,1458240,0],#[-453600,-378000,-352800,-295680,-336000,-142800,-327600,-151200,-396480,-112560,-527520,1656480,0,0,1485120,0,-325920,2646000,-453600,329280,-204960,0,-453600,2856000,-336000,-623280,0,337680,-453600,3066000,-453600,206640,-139440,-189840,-82320,3276000],#[0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-33600,-33600,-53760,0,0,0,0,0,0,0,0,0,0,0,0,-33600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow24 : Array (Array ℤ) := #[#[0,87360,0,0,60480,0,114240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,107520,0,161280,0,0,134400,0],#[0,-73920,0,0,-100800,0,-47040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-53760,0,0,0,0,-26880,0],#[0,0,-191520,-191520,0,0,0,0,0,0,0,0,-191520,0,0,0,0,-181440,-191520,0,0,0,0,-191520,0,0,0,0,0,0,0,0,-191520,-191520,0,0],#[0,0,191520,191520,0,0,0,0,0,0,0,0,191520,0,0,0,0,191520,181440,0,0,0,0,191520,0,0,0,0,0,0,0,0,191520,191520,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-82320,0,0,0,0,0,-92400,0,0,0,0,0,0,0,0,0,0,0,0,0,-82320,-82320,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,99120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,99120,0,0,99120,0],#[0,0,134400,134400,0,0,0,0,0,0,0,0,134400,0,0,0,0,134400,124320,0,0,0,0,134400,0,0,0,0,0,0,0,0,134400,134400,0,0],#[0,0,-126000,-126000,0,0,0,0,0,0,0,0,-126000,0,0,0,0,-126000,-126000,0,0,0,0,-126000,0,0,0,0,0,0,0,0,-126000,-126000,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,20160,0],#[0,-20160,0,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20160,0,0,0,0,0,0]]
def realCashRow25 : Array (Array ℤ) := #[#[0,-26880,0,0,0,0,-33600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-47040,0,-80640,0,0,-53760,0],#[0,53760,0,0,80640,0,47040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33600,0,0,0,0,26880,0],#[0,1424640,1108800,1108800,1424640,0,1404480,0,231840,231840,0,0,1108800,231840,110880,110880,231840,1108800,1118880,231840,110880,110880,231840,1108800,0,0,231840,231840,0,1424640,0,1404480,1108800,1108800,1404480,0],#[-80640,-5040,20160,544320,36960,-139440,45360,-114240,0,0,45360,1656480,0,-53760,1485120,0,514080,2646000,-80640,95760,-126000,-325920,-80640,2856000,33600,589680,-383040,223440,-80640,3066000,-80640,80640,0,650160,-82320,3276000],#[0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0],#[0,0,0,-6720,0,0,0,0,0,0,0,-20160,0,0,0,0,0,-20160,0,0,0,0,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,22680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4200,0,0,0,0,17640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4200,0,0,0,0],#[0,0,0,0,0,0,17640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4200,0,0,0,0],#[0,4200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4200,0,0,0,0],#[0,0,0,0,0,0,17640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow26 : Array (Array ℤ) := #[#[0,0,-26880,-11760,-10080,0,0,0,0,0,0,-10080,0,0,0,0,0,1680,0,0,0,0,0,-6720,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,15120,0,0,16800,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1680,0,0,0,0],#[0,16800,0,0,18480,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0],#[0,0,-48720,-40320,0,0,0,0,0,0,0,0,-82320,0,0,0,0,-40320,-90720,0,0,0,0,-30240,0,0,0,0,0,0,0,0,-90720,-82320,0,0],#[0,0,82320,90720,0,0,0,0,0,0,0,0,30240,0,0,0,0,90720,40320,0,0,0,0,82320,0,0,0,0,0,0,0,0,40320,48720,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-18060,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34860,0,0,16800,0],#[0,0,42000,50400,0,0,0,0,0,0,0,0,0,0,0,0,0,50400,8400,0,0,0,0,42000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8400,0,0,0],#[0,0,0,8400,0,0,0,0,0,0,0,0,-42000,0,0,0,0,8400,-33600,0,0,0,0,0,0,0,0,0,0,0,0,0,-33600,-42000,0,0]]
def realCashRow27 : Array (Array ℤ) := #[#[0,7140,0,0,0,0,23100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-7140,0],#[0,0,0,0,0,0,4200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,7140,0,0,0,0,27300,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-7140,0],#[0,-16380,0,0,0,0,-17220,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-48720,0,0,-32340,0],#[0,0,0,0,0,0,27720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,32340,0,0,48720,0,31500,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16380,0],#[0,1431780,966000,957600,1417920,0,1432620,0,231840,231840,0,1265040,1018080,231840,110880,110880,231840,957600,1008000,231840,110880,110880,231840,966000,0,0,231840,231840,0,0,0,1480920,1008000,1008000,1467060,0],#[-80640,-5040,20160,544320,33600,-38640,62160,21840,0,18480,45360,1656480,0,-76440,1485120,50400,514080,2646000,-80640,132300,0,-90720,-80640,2856000,36960,589680,-131040,176400,-80640,3066000,-80640,0,16800,650160,43680,3276000],#[0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,1680,0,0,0,0,0,0,0],#[0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,-6720,0]]
def realCashRow28 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1653120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1656480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-1680,0,0,0,0,-3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-18480,0,-10080,0],#[0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8400,0],#[0,0,6720,6720,6720,0,0,0,0,0,0,0,-3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,-557760,-577920,0,0,0,0,0,0,0,0,0,0,0,0,-557760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,557760,0,0,0,0,584640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,450240,0,0,0,0,477120,0],#[0,107520,0,0,0,0,134400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0],#[0,0,-52080,-52080,0,0,0,0,0,0,0,0,-62160,0,0,0,0,-48720,-52080,0,0,0,0,-58800,0,0,0,0,0,0,0,0,-68880,-68880,0,0],#[0,0,68880,68880,0,0,0,0,0,0,0,0,58800,0,0,0,0,0,0,0,0,0,0,62160,0,0,0,0,0,0,0,0,52080,52080,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0,0,0,0,0,0,0,0],#[0,0,11760,11760,0,0,0,0,0,0,0,0,1680,0,0,0,0,5040,0,0,0,0,0,5040,0,-5040,0,0,-5040,0,0,0,-5040,-5040,0,0]]
def realCashRow29 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,13440,13440,0,0,0,0,0,0,0,0,3360,0,0,0,0,6720,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,-3360,-3360,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,-220080,-220080,0,0,0,-220080,0,0,-220080,0,0,-220080,0,0,-220080,0,0,0,-220080,-220080,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,240240,0,0,240240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240240,0,0,240240,0,0,0,0,0,0,0],#[0,445200,0,0,0,0,453600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-94080,0,0,292320,0,-84000,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,547680,0,0,0,0,456960,0],#[0,0,0,0,-282240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-453600,0,0,0,0,-445200,0],#[0,0,0,0,0,0,-26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-430080,0,0,0,0,-456960,0],#[0,456960,0,0,0,0,430080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,3360,3360,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow30 : Array (Array ℤ) := #[#[0,0,23520,23520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,927360,969360,969360,1285200,0,920640,703920,472080,472080,703920,0,979440,472080,351120,351120,472080,976080,986160,472080,351120,351120,472080,976080,0,703920,472080,472080,703920,1464960,0,0,986160,986160,1464960,0],#[-320880,-245280,-220080,-161280,-203280,1649760,-194880,542640,0,40320,-194880,0,0,0,1485120,0,-189840,2646000,-320880,1582560,-3360,-63840,-320880,2856000,-206640,-354480,-120960,616560,-320880,3066000,-320880,0,0,-53760,50400,3276000],#[0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,53760,0,0,26880,0,67200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,80640,0,0,53760,0],#[0,-26880,0,0,-53760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-40320,0,0,0,0,-26880,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-115920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-115920,-115920,0,0],#[0,0,0,0,0,0,132720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,132720,0,0,132720,0],#[0,0,0,0,0,0,0,0,33600,33600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,8400,8400,0,0,0,0,0,0,0,0,8400,0,0,0,0,8400,0,0,0,0,0,8400,0,0,0,0,0,0,0,0,8400,8400,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33600,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow31 : Array (Array ℤ) := #[#[0,-87360,0,0,-87360,0,-67200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-87360,0,-67200,0,0,-67200,0],#[0,67200,0,0,67200,0,87360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,67200,0,87360,0,0,87360,0],#[0,-26880,0,0,0,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-33600,0,0,-6720,0],#[0,6720,0,0,33600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,26880,0],#[0,1458240,1142400,1142400,1458240,0,1438080,670320,151200,151200,670320,0,1142400,151200,30240,30240,151200,1142400,1142400,151200,30240,30240,151200,1142400,0,670320,151200,151200,670320,1458240,0,1438080,1142400,1142400,1438080,0],#[0,75600,100800,-126000,117600,-162960,126000,-181440,-225120,0,126000,1654800,0,0,1485120,0,-156240,2646000,0,28560,-159600,-233520,0,2856000,114240,0,-225120,102480,0,3066000,0,47040,-159600,-20160,-115920,3276000],#[0,0,0,33600,0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-18480,0,0,0,0,0,0],#[0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,13440,13440,0,0,0,13440,0,0,13440,0,0,13440,0,0,13440,0,0,0,13440,13440,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0],#[0,0,0,-16800,0,0,0,0,0,0,0,-10080,0,0,0,0,0,-10080,0,0,0,0,0,-10080,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow32 : Array (Array ℤ) := #[#[0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25200,0,0,0,0,0,0,25200,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0],#[0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20160,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0],#[0,0,0,-1125600,0,0,0,0,0,0,0,-1145760,0,0,0,0,0,0,0,0,0,0,0,-1092000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1212960,0,0,1152480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1246560,0,0,1226400,0],#[0,-73920,0,0,-94080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-60480,0],#[0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,-10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,-10080,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,-53760,-36960,0,0,0,-53760,0,0,-36960,0,0,-53760,0,0,-36960,0,0,0,-53760,-36960,0,0,0,0,0,0,0,0]]
def realCashRow33 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,20160,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40320,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,78960,62160,0,0,0,0,0,0,0,0,0,0,0,0,0,75600,0,0,0,0,0,75600,0,0,0,0,0,0,0,0,0,58800,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,-55440,-55440,0,0,0,-55440,0,0,-55440,0,0,-55440,0,0,-55440,0,0,0,-55440,-55440,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,75600,0,0,75600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,75600,0,0,75600,0,0,0,0,0,0,0],#[0,-1557360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1305360,0,0,0,0],#[0,1396080,0,0,1305360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1648080,0,0,1557360,0],#[0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,238560,0,0,188160,0],#[0,-188160,0,0,-238560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0,0],#[0,252000,905520,922320,322560,0,0,514080,151200,151200,514080,1244880,908880,151200,30240,30240,151200,915600,918960,151200,30240,30240,151200,915600,0,514080,151200,151200,514080,0,0,0,915600,925680,70560,0]]
def realCashRow34 : Array (Array ℤ) := #[#[0,75600,105840,30240,104160,62160,100800,1137360,0,94080,179760,1683360,156240,2676240,1476720,0,0,2654400,0,1599360,75600,-8400,0,2847600,117600,0,0,0,0,3074400,0,1495200,0,136080,120960,3267600],#[0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-33600,0],#[0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33600,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,13440,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,5040,5040,0,0,0,0,0,0,0,0,-5040,0,0,0,0,-1680,-10080,0,0,0,0,-1680,0,0,0,0,0,0,0,0,-11760,-11760,0,0],#[0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8400,0,0,0,0,0,0],#[0,13440,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-94080,0,0,0,0,-80640,0],#[0,107520,0,0,0,0,120960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0]]
def realCashRow35 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,0,0,0,-16800,-16800,0,0],#[0,0,16800,16800,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-339360,-339360,0,0,0,0,0,0,0,0,-349440,0,0,0,0,-346080,0,0,0,0,0,-346080,0,-356160,0,0,-356160,0,0,0,-356160,-356160,0,0],#[0,0,364560,364560,0,0,0,0,0,0,0,0,354480,0,0,0,0,357840,0,0,0,0,0,357840,0,0,0,0,0,0,0,0,347760,347760,0,0],#[0,-1056720,0,0,0,0,-1036560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,670320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1036560,0,0,0,0,1056720,0],#[0,0,0,0,537600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1459920,0,0,0,0,1458240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1029840,0,0,0,0,1028160,0],#[0,-1028160,0,0,0,0,-1029840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1458240,0,0,0,0,-1459920,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,3360,0,0,0,0,0,0,0,0],#[0,18480,618240,618240,934080,0,0,352800,120960,120960,352800,0,628320,120960,0,0,120960,624960,633360,120960,0,0,120960,624960,0,352800,120960,120960,352800,549360,0,0,635040,635040,571200,0],#[30240,105840,131040,189840,147840,2002560,156240,336000,299040,374640,156240,0,110880,2407440,1485120,0,161280,2646000,30240,1596000,359520,638400,30240,2856000,147840,236880,282240,0,30240,3066000,30240,2394000,0,297360,401520,3276000]]
def realCashRow36 : Array (Array ℤ) := #[#[0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-840,0],#[0,0,0,0,0,0,840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840,0,0,0,0],#[0,840,0,0,840,0,840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840,0,840,0,0,0,0],#[0,3360,3360,3360,3360,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,3360,0,0,0,0,0,3360,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-6720,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,47040,0,0,26880,0,60480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,67200,0,0,47040,0],#[0,-20160,0,0,-40320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-33600,0,0,0,0,-20160,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3360,-3360,0,0],#[0,0,3360,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-119280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-119280,-119280,0,0]]
def realCashRow37 : Array (Array ℤ) := #[#[0,0,0,0,0,0,136080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,136080,0,0,136080,0],#[0,0,3360,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,8400,8400,0,0,0,0,0,0,0,0,5040,0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,5040,0,0],#[0,-20160,0,0,0,0,-13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20160,0,0,0,0],#[0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,20160,0],#[0,1458240,1142400,1142400,1458240,0,1438080,670320,151200,151200,670320,0,1145760,151200,30240,30240,151200,1142400,0,151200,30240,30240,151200,1142400,0,670320,151200,151200,670320,1458240,0,1438080,1145760,1145760,1438920,0],#[0,75600,100800,-126000,117600,979440,126000,-181440,-225120,0,126000,1656480,0,0,1485120,0,-156240,2646000,0,24360,-159600,-228480,0,2856000,117600,0,-228480,101640,0,3066000,0,46200,-168000,-20160,-119280,3276000],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,3360,3360,0,0,0,3360,0,0,3360,0,0,3360,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1644720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow38 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,1648080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,11760,11760,0,0,0,0,0,0,0,0,1680,0,0,0,0,5040,-3360,0,0,0,0,5040,0,0,0,0,0,0,0,0,-5040,-5040,0,0],#[0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8400,0,0,0,0,0,0],#[0,-13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0],#[0,13440,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,40320,0],#[0,0,-309120,-309120,0,0,0,0,0,0,0,0,-319200,0,0,0,0,-315840,0,0,0,0,0,-315840,0,-325920,0,0,-325920,0,0,0,-325920,-325920,0,0],#[0,0,334320,334320,0,0,0,0,0,0,0,0,324240,0,0,0,0,327600,0,0,0,0,0,327600,0,0,0,0,0,0,0,0,317520,317520,0,0],#[0,-1436400,0,0,0,0,-1458240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1458240,0,0,0,0,-1480080,0],#[0,1480080,0,0,0,0,1458240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1458240,0,0,0,0,1436400,0],#[0,-1680,648480,648480,964320,0,0,383040,151200,151200,383040,0,658560,151200,30240,30240,151200,655200,663600,151200,30240,30240,151200,655200,0,383040,151200,151200,383040,0,0,0,665280,665280,8400,0],#[0,75600,100800,161280,117600,1963920,126000,312480,268800,344400,126000,0,0,1370880,1485120,2943360,131040,2646000,0,1599360,322560,577920,0,2856000,114240,287280,252000,1619520,0,3066000,0,0,0,267120,378000,3276000]]
def realCashRow39 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3360,0,0,-10080,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,23520,16800,16800,0,0,0,0,0,0,0,0,0,0,0,0,11760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-15120,0,-15120,0,0,-15120,0],#[0,15120,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1680,3360,0,0,0,0,0,0,0,0,0,0,0,0,-1680,0,0,0,0,-1680,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,1680,0,0,0,-1680,0,0,-1680,0,0,-1680,0,0,-3360,0,0,0,-1680,-3360,0,0,0,0,0,0,0,0],#[0,0,8400,5040,0,0,0,0,0,0,0,0,11760,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,1680,0,0,0,0,0,0],#[0,21840,0,0,5040,0,0,0,0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0],#[0,47040,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,87360,0,0,26880,0]]
def realCashRow40 : Array (Array ℤ) := #[#[0,0,0,0,-60480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-33600,0,0,0,0,-20160,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-5040,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,-1680,0,0,0],#[0,0,0,1680,0,0,0,0,0,0,0,0,-3360,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,178080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,16800,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1680,0,0,0,0,-1680,0,0,0,0,0,0,0,0],#[0,0,1680,1680,0,0,0,0,0,0,0,0,1680,0,0,0,0,5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0],#[0,0,6720,8400,0,0,0,0,0,0,0,0,3360,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,6720,0,0],#[0,0,0,0,0,0,0,0,21840,23520,0,0,0,20160,0,0,20160,0,0,20160,0,0,18480,0,0,0,20160,18480,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3360,0,0,-1680,0,0,0,0,0,0,0],#[0,-64680,0,0,-89880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,81480,0,94920,0,0,69720,0],#[0,-69720,0,0,-94920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76440,0,89880,0,0,64680,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,201600,0,134400,0,0,174720,0]]
def realCashRow41 : Array (Array ℤ) := #[#[0,-174720,0,0,-134400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0],#[0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3360,0,0,-15120,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,5040,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,0,0],#[0,1431360,974400,976080,1456560,0,0,0,230160,228480,6720,0,974400,231840,107520,107520,231840,987840,0,231840,107520,107520,233520,984480,0,10080,231840,233520,21840,1291920,0,1280160,982800,986160,1305360,0],#[-77280,-3360,24360,537600,36960,968520,47880,-35280,-61320,28560,45360,1664040,0,0,1479240,0,507360,2667000,-77280,1592640,3360,-63840,-77280,2851800,38640,582960,-63000,262080,-77280,3070200,-77280,206640,-4200,640080,44520,3255000],#[0,0,0,0,0,0,0,1680,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,1680,0,0,0,0,0,0,0],#[0,0,0,0,-18022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,18022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0],#[0,0,3360,3360,3360,0,0,0,0,0,0,0,-8858,0,0,0,0,3360,0,0,0,0,0,3360,0,0,0,0,0,3360,0,0,3360,0,0,0],#[0,3360,0,0,0,0,0,0,0,0,0,0,39098,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53760,30240,0,0]]
def realCashRow42 : Array (Array ℤ) := #[#[0,0,-39098,-32378,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,13440,0,0,25658,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18938,0,0,0,0,32378,0],#[0,-5498,0,0,6720,0,7942,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0],#[0,0,-7942,0,0,0,0,0,0,0,0,0,-77585,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0,0,0,-50705,-42764,0,0],#[0,0,42764,50705,0,0,0,0,0,0,0,0,-26880,0,0,0,0,0,0,0,0,0,0,77585,0,0,0,0,0,0,0,0,0,7942,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43680,57120,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,34822,42764,0,0,0,0,0,0,0,0,-32378,0,0,0,0,75142,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-7942,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9164,0,0,0],#[0,0,458,8400,0,0,0,0,0,0,0,0,-66742,0,0,0,0,40778,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-33142,-34364,0,0],#[0,-65062,0,0,25658,0,-49789,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-132873,0,0,0,0,-117600,0],#[0,117600,0,0,208320,0,132873,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49789,0,0,0,0,65062,0]]
def realCashRow43 : Array (Array ℤ) := #[#[0,26880,0,0,147840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-26880,0],#[0,1444800,1036102,1028160,1311622,0,1458240,0,151200,151200,0,0,1105745,151200,30240,30240,151200,995782,0,151200,30240,30240,151200,1001280,0,0,151200,151200,0,1466182,0,0,1078865,1070924,1479622,0],#[0,75600,100800,542640,117600,979440,160516,-34822,-110880,-96065,126000,1656480,0,2,1485120,0,514080,2646000,0,1599360,-64602,-153643,0,2856000,117600,670320,-161585,74380,0,3066000,0,18938,-53760,650160,-24282,3276000],#[0,0,0,0,0,0,0,-55440,0,0,-62160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-62160,0,0,-68880,0,0,0,0,0,0,0],#[0,0,-13440,-13440,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,77280,0,70560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,77280,0,77280,0,0,0,0],#[0,57120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-20160,0,0,0,0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,-6720,0,0,0,0,-6720,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0],#[0,0,0,0,0,0,0,0,-10080,-10080,0,0,0,-10080,0,0,-16800,0,0,-10080,0,0,-16800,0,0,0,-10080,-16800,0,0,0,0,0,0,0,0]]
def realCashRow44 : Array (Array ℤ) := #[#[0,13440,6720,6720,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0],#[0,0,3360,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,13440,0,0,10080,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,30240,0,0,0,0],#[0,0,0,0,-3360,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0],#[0,0,3360,0,0,0,0,0,0,0,0,0,-13440,0,0,0,0,0,0,0,0,0,0,11760,0,0,0,0,0,0,0,0,3360,0,0,0],#[0,0,0,-3360,0,0,0,0,0,0,0,0,-11760,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,-3360,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,124320,178080,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,3360,0,0,0,0,0,0,0,0,0,-13440,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0],#[0,0,11760,8400,0,0,0,0,0,0,0,0,-5040,0,0,0,0,21840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11760,8400,0,0],#[0,0,0,0,0,0,0,0,100800,100800,0,0,0,100800,0,0,94080,0,0,100800,0,0,94080,0,0,0,100800,94080,0,0,0,0,0,0,0,0]]
def realCashRow45 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,-73920,0,0,-80640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-80640,0,0,-80640,0,0,0,0,0,0,0],#[0,-6720,0,0,-97440,0,-8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-89040,0,0,0,0,0,0],#[0,42000,0,0,0,0,89040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8400,0,97440,0,0,0,0],#[0,48720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,26880,0,0,-63840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-63840,0,0,0,0,0,0],#[0,33600,0,0,0,0,63840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63840,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,-13440,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,13440,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0],#[0,1444800,1149120,1152480,1461600,0,1387680,0,151200,151200,6720,0,1165920,151200,30240,30240,157920,1139040,0,151200,30240,30240,157920,1140720,0,6720,151200,157920,13440,1458240,0,1377600,1149120,1152480,0,0],#[0,75600,100800,599760,117600,979440,129360,-178080,-235200,-169680,126000,1656480,0,0,1485120,0,514080,2646000,0,1599360,-161280,-235200,0,2856000,127680,663600,-231840,159600,0,3066000,0,26880,-178080,636720,-117600,3276000],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,0,0,0,0,0,0]]
def realCashRow46 : Array (Array ℤ) := #[#[0,0,0,8400,8400,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1656107,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1659467,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,31920,0,0,0,0,0,0,0,0,0,11760,0,0,0,0,25947,0,0,0,0,0,25200,0,0,0,0,0,0,0,0,5040,5040,0,0],#[0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19413,5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,-1404480,-1424640,0,0,0,0,0,0,0,0,0,0,0,0,-1404480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,80640,0,0,0,0,107520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1431360,0,0,0,0,1458240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1350720,0],#[0,0,-747,0,0,0,0,0,0,0,0,0,-20907,0,0,0,0,0,0,0,0,0,0,-7467,0,0,0,0,0,0,0,0,-28373,-27627,0,0],#[0,0,27627,28373,0,0,0,0,0,0,0,0,7467,0,0,0,0,0,0,0,0,0,0,20907,0,0,0,0,0,0,0,0,0,747,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-16427,0,0,0,0,0,0,0,0,0,0]]
def realCashRow47 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],#[0,0,1404293,1404293,0,0,0,0,0,0,0,0,1387120,0,0,0,0,1397573,0,0,0,0,0,1397573,0,1380400,0,0,1380400,0,0,0,1380400,1380400,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,747,0,0,0],#[0,0,-1372747,-1372000,0,0,0,0,0,0,0,0,-1389173,0,0,0,0,-1378720,0,0,0,0,0,-1379467,0,0,0,0,0,0,0,0,-1395893,-1395893,0,0],#[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,13440,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9707,9707,0,0,0,0,0,0,0,0],#[0,0,17173,17173,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,0,-13440,0,0,0,0,0,0,0],#[0,47040,2357040,2357040,2672880,0,0,2085253,1860507,1860507,2085253,0,2374213,1860507,1739547,1739547,1860507,2363760,2385227,1860507,1739547,1739547,1860507,2363760,0,2098693,1860507,1860507,2098693,0,0,0,2380933,2380933,134400,0],#[-1709307,-1633707,-1607019,-1540933,-1595067,251448,-1583307,0,-1437512,-1371253,-1583306,-11,-1628667,1370880,1482144,1350720,-1584613,2646000,-1709307,1599360,-1404659,-2844053,-1709307,2852280,-1591707,-1495573,-1465885,1627920,-1709307,3069720,-1709307,0,-5,-1435093,-1330560,3276000],#[0,0,0,12880,8400,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-11200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow48 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1662080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1665440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,22400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,9520,0,0,0,0,0,0,0,0,0,-10640,0,0,0,0,5040,-17360,0,0,0,0,2800,0,0,0,0,0,0,0,0,-17360,-17360,0,0],#[0,0,2240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,-1458240,-1478400,0,0,0,0,0,0,0,0,0,0,0,0,-1458240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,107520,0,0,0,0,120960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1471680,0,0,0,0,1485120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1364160,0,0,0,0,0,0],#[0,0,-2240,0,0,0,0,0,0,0,0,0,-22400,0,0,0,0,0,0,0,0,0,0,-8960,0,0,0,0,0,0,0,0,-31360,-29120,0,0],#[0,0,29120,31360,0,0,0,0,0,0,0,0,8960,0,0,0,0,0,0,0,0,0,0,22400,0,0,0,0,0,0,0,0,0,2240,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8960,0,0,0,0,0,0,0,0,0,0],#[0,0,1447600,1447600,0,0,0,0,0,0,0,0,1436400,0,0,0,0,1440880,0,0,0,0,0,1440880,0,1429680,0,0,1429680,0,0,0,1431920,1429680,0,0]]
def realCashRow49 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-1423520,-1421280,0,0,0,0,0,0,0,0,-1443680,0,0,0,0,-1428000,0,0,0,0,0,-1430240,0,0,0,0,0,0,0,0,-1452640,-1439200,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,11200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0],#[0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,-26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2240,2240,0,0,0,0,0,0,0,0],#[0,0,24640,24640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-2240,2410800,2410800,2726640,0,0,2146480,1915760,1915760,2146480,0,2422000,1915760,1794800,1794800,1915760,2417520,2426480,1915760,1794800,1794800,1915760,2417520,0,2146480,1915760,1915760,2146480,94080,0,0,2428720,2428720,0,0],#[-1764560,-1688960,-1659280,-1602160,-1650320,211680,-1638560,0,-1486800,-1419040,-1638560,0,-1683920,1350720,1476160,1391040,-1632400,2646000,-1764560,1599360,-1433040,-2941120,-1764560,2844800,-1646960,-1556800,-1518160,1627920,-1764560,3077200,-1764560,0,0,-1496320,-1384320,3276000],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5040,0,0,0,0,0,-1680,0,0,0,-1680,-5040,0,0,0,0,0,0,0,0],#[0,0,13440,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,0,5040,1680,0,0]]
def realCashRow50 : Array (Array ℤ) := #[#[0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,-3360,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,-8400,0,0,0,0,0,0,0,0,-8400,-11760,0,0],#[0,0,8400,5040,0,0,0,0,0,0,0,0,11760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3360,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5040,-8400,0,0],#[0,0,3360,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0],#[0,0,-1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3360,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8400,0,-5040,0,0,-5040,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5040,0,0,0,0,0,-5040,0,0,0,-3360,-5040,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0]]
def realCashRow51 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0],#[0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,5040,5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1654800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1658160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0],#[0,0,0,3360,0,0,0,0,0,0,0,0,-13440,0,0,0,0,0,0,0,0,0,0,40320,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,-15120,0,0,5040,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,-3360,0,0,0]]
def realCashRow52 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0],#[0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,87360,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,114240,0,188160,0,0,127680,0],#[0,-100800,0,0,-161280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-73920,0,0,0,0,-60480,0],#[0,0,43680,57120,0,0,0,0,0,0,0,0,30240,0,0,0,0,0,0,0,0,0,0,84000,0,0,0,0,0,0,0,0,43680,40320,0,0],#[0,0,30240,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23520,30240,0,0],#[0,0,-70560,-67200,0,0,0,0,0,0,0,0,-84000,0,0,0,0,0,0,0,0,0,0,-30240,0,0,0,0,0,0,0,0,-70560,-73920,0,0],#[0,0,30240,23520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,26880,0,0],#[0,0,5040,6720,0,0,0,0,0,0,0,0,-5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0],#[0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,8400,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,1680,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,47040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0]]
def realCashRow53 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,100800,100800,0,0,0,100800,0,0,95760,0,0,100800,0,0,95760,0,0,0,97440,95760,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,60480,0,0,0,0,60480,0,0,5040,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,-75600,0,0,-80640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-80640,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-87360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,84000,0,154560,0,0,87360,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,77280,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,87360,0,0,0,0],#[0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100800,0,80640,0,0,73920,0],#[0,-73920,0,0,-80640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,-6720,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0,0,0,0,0],#[0,1384320,979440,979440,1456560,0,0,660240,151200,151200,670320,0,989520,151200,30240,30240,156240,979440,0,151200,30240,30240,156240,947520,0,670320,154560,156240,685440,1280160,0,1218000,987840,994560,1290240,0],#[0,73920,100800,-136080,117600,2634240,126000,-21840,-119280,20160,126000,0,0,0,1485120,0,-156240,2654400,0,1589280,3360,-72240,0,2856000,117600,0,0,344400,0,3066000,0,268800,-5040,-20160,42000,3267600],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0,0,0,0,0,0,0]]
def realCashRow54 : Array (Array ℤ) := #[#[0,0,6720,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,13440,6720,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3360,0,0,0,0,0,0,0,0,6720,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,0,0],#[0,0,-5040,-5040,1680,0,0,0,0,0,0,0,0,0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,-6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,6720,0,0,0,0],#[0,0,0,0,0,0,0,0,117600,117600,0,0,0,117600,0,0,110880,0,0,117600,0,0,110880,0,0,0,107520,97440,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-204960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-26880,0,0,0,0,0,-26880,0,0,0,0,0,-26880,0,0,0,-26880,0,0]]
def realCashRow55 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80640,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-134400,0,0,0,0,0,-30240,0,0,0,0,0,0,0,0,40320,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,94080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-35280,0,45360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-35280,0,45360,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-90720,0,0,0,0,0,-80640,0,0,0,0,0,-80640,0,0,0,-60480,0,0],#[0,0,117600,117600,0,0,0,0,0,0,0,0,0,0,0,0,0,117600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,97440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-104160,0,-90720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-16800,0,-3360,0,0,0,0],#[0,0,0,0,-87360,0,-73920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0],#[0,0,742560,742560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,873600,0,0,0,0,0,0,0,0,903840,903840,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,772800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-903840,-903840,0,0,0,0,0,0,0,0,-873600,0,0,0,0,0,0,0,0,0,0,-772800,0,0,0,0,0,0,0,0,-742560,-742560,0,0]]
def realCashRow56 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0,0,0,0],#[0,0,-967680,-967680,0,0,0,0,0,0,0,0,-927360,0,0,0,0,-940800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-799680,-806400,0,0],#[0,0,814800,814800,0,0,0,0,0,0,0,0,0,0,0,0,0,841680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,982800,976080,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,855120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,-55440,-55440,0,0,0,-55440,0,0,0,0,0,-55440,0,0,-62160,0,0,0,-65520,-75600,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,60480,0,0,0,0,60480,0,0,0,0,0,0,0,0,0,0,0,0,10080,13440,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,82320,0,0,75600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,75600,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-104160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-67200,0,0,0,0],#[0,0,0,0,67200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,171360,0,104160,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,67200,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,16800,0,0,0,0]]
def realCashRow57 : Array (Array ℤ) := #[#[0,0,0,0,-16800,0,-16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,235200,168000,168000,1589280,0,1582560,507360,151200,151200,514080,0,982800,151200,30240,30240,157920,154560,0,151200,30240,30240,157920,40320,0,514080,161280,171360,520800,1485120,0,1471680,0,6720,0,0],#[0,75600,100800,30240,0,979440,126000,680400,0,231840,126000,1656480,156240,-114240,1485120,0,0,2646000,0,1599360,972720,1716960,0,2856000,0,0,1653120,0,0,3066000,0,0,0,136080,1107120,3276000],#[0,0,0,0,0,0,0,0,0,0,0,0,11760,0,0,0,0,0,0,0,0,0,0,11760,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,-3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,871920,0,0,0,0,0,0,0,0,-8400,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8400,0,0],#[0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,0,0,0],#[0,0,0,-163800,0,0,0,0,0,0,0,0,0,0,0,0,0,-177240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,40320,0,0,35280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,5040,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3360,0,0,0,0,-5040,0],#[0,183960,0,0,178920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,145320,0,148680,0,0,143640,0]]
def realCashRow58 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,20160,0,0,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,103320,0,0,103320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,5040,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-37800,0,0,0,0,0,0,0,0,0,0,-57960,0,0,0,0,0,0,0,0,-98280,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-98280,0,0,0,0,0,0],#[0,0,0,-175560,0,0,0,0,0,0,0,0,0,0,0,0,0,-155400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,177240,0,0,182280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,135240,0,143640,0,0,143640,0],#[0,33600,0,0,38640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8400,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,924000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-924000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33600,0,0,0,0,0,33600,0,0,0,0,3360,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,-11760,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def realCashRow59 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25200,0,0,0],#[0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8400,0,0],#[0,0,0,0,0,0,0,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,20160,0,0,20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15120,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49560,0,34440,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,121800,0,116760,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20160,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0],#[0,0,0,0,0,0,0,-630000,0,0,-635040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-650160,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,650160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,635040,0,0,630000,0,0,0,0,0,0,0],#[0,1260840,813960,913920,1265880,0,0,-5040,0,0,0,0,924000,0,-120960,-120960,0,913920,0,0,-120960,-120960,0,0,0,15120,-3360,0,25200,1328040,0,1338120,920640,922320,1348200,0]]
def realCashRow60 : Array (Array ℤ) := #[#[151200,231840,252000,524160,268800,2634240,277200,383040,-18480,92400,277200,0,252000,0,1485120,0,1149120,2654400,151200,1589280,168840,0,151200,2856000,268800,569520,917280,291480,151200,3066000,151200,0,60480,0,112560,3267600],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,8400,6720,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8400,0,0,0],#[0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,-3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,13440,0,0,0,-3360,0,0,-3360,0,0,-3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,3360,16800,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,3360,0,0,0,0,0,0,0,0],#[0,0,0,0,5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-302400,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,90720,0,0,0,0,5040,0]]
def realCashRow61 : Array (Array ℤ) := #[#[0,0,0,216720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,-20160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,20160,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6720,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16800,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,-5040,0,0,0,0,0,-5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,13440,0,0,0,0,0,0,0,0,-31920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,40320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,20160,0,0,25200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,-137760,0,0,-142800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50400,0,142800,0,0,137760,0]]
def realCashRow62 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,107520,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21840,0,0,0,0,0,0],#[0,0,0,0,0,0,0,-892080,0,0,-892080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-650160,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,650160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,892080,0,0,892080,0,0,0,0,0,0,0],#[0,1451520,-310800,960960,1456560,0,0,0,230160,216720,0,0,1004640,233520,95760,95760,233520,945840,0,235200,95760,95760,230160,1004640,0,-241920,228480,230160,-236880,1493520,0,1486800,0,982800,1491840,0],#[-65520,0,15120,786240,38640,2634240,42000,16800,-87360,1013040,48720,0,21840,50400,1485120,0,1406160,2654400,-65520,1592640,1293600,-60480,-65520,2856000,35280,564480,-87360,0,-65520,3066000,-65520,0,0,0,-151200,3267600],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-26880,-43680,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-84000,0,0,0],#[0,0,0,87360,0,0,0,0,0,0,0,0,0,0,0,0,0,33600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0],#[0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1680,0,0,1680,0]]
def realCashRow63 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,-252000,-238560,0,0,0,-283920,0,0,0,0,0,-252000,0,0,-252000,0,0,0,0,-252000,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,31920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,255360,268800,0,0,0,223440,0,0,0,0,0,0,0,0,255360,0,0,0,0,255360,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,31920,0,0,0,0,0,255360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15120,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0],#[0,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1575840,0,0,0],#[0,0,0,0,0,0,1592640,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,-33600,0,0,0,0,0,-33600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40320,0,0]]
def realCashRow64 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,68880,0,0],#[0,0,0,-73920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42000,0,0],#[0,0,0,75600,0,0,0,0,0,0,0,0,0,0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,20160,0,0,5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,0,0],#[0,0,0,0,0,0,0,-630000,0,0,-650160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-388080,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,388080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,650160,0,0,630000,0,0,0,0,0,0,0],#[0,1478400,0,0,1483440,0,0,241920,13440,0,262080,0,0,45360,-120960,-120960,-30240,-20160,0,268800,-120960,-120960,13440,0,0,0,11760,13440,25200,0,0,1486800,84000,-31920,1491840,0],#[151200,216720,282240,524160,507360,2634240,8400,957600,917280,2521680,265440,0,238560,-114240,1485120,0,902160,2654400,151200,0,982800,913920,151200,2856000,0,322560,917280,136080,151200,3066000,151200,0,969360,0,1342320,3267600],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-18480,0,0,0,0,-5040,0,0,0,0,0,0,0,0]]
def realCashRow65 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,-5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,6720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,6720,0],#[0,0,0,0,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1271760,0,0,-1291920,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1293600,0,0,1048320,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,245280,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,245280,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1293600,0,0,1021440,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,272160,0]]
def realCashRow66 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,3360,-13440,0,0,0,0,0,0,0,0,0,0,0,0,-13440,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,16800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13440,0,0,0,0,0,0,0,0],#[0,65520,0,0,5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-60480,0],#[0,0,0,0,26880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26880,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,87360,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60480,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1582560,0,0,0],#[0,0,0,0,0,0,1599360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,8400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42000,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6720,0,0,0,0,20160,0,0,0,0,0,0,0,0]]
def realCashRow67 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,60480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,90720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-90720,0],#[0,0,0,0,-336000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-120960,0,0,0,0],#[0,0,0,0,120960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,336000,0,0,456960,0],#[0,0,0,0,0,0,0,0,0,0,-5040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,257040,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,15120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,-257040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5040,0,0,-15120,0,0,0,0,0,0,0],#[0,0,0,0,1357440,0,0,257040,104160,120960,262080,0,0,0,0,0,0,0,0,0,0,0,120960,0,0,0,102480,107520,20160,0,0,-151200,0,0,0,0],#[30240,124320,248640,1816080,161280,2635920,277200,960960,917280,2609040,268800,0,124320,1214640,1485120,436800,257040,2646000,30240,0,982800,917280,30240,2856000,147840,332640,917280,1779120,30240,3066000,30240,0,982800,645120,1342320,3276000]]
def realCashRows : Array (Array (Array ℤ)) := #[realCashRow0,realCashRow1,realCashRow2,realCashRow3,realCashRow4,realCashRow5,realCashRow6,realCashRow7,realCashRow8,realCashRow9,realCashRow10,realCashRow11,realCashRow12,realCashRow13,realCashRow14,realCashRow15,realCashRow16,realCashRow17,realCashRow18,realCashRow19,realCashRow20,realCashRow21,realCashRow22,realCashRow23,realCashRow24,realCashRow25,realCashRow26,realCashRow27,realCashRow28,realCashRow29,realCashRow30,realCashRow31,realCashRow32,realCashRow33,realCashRow34,realCashRow35,realCashRow36,realCashRow37,realCashRow38,realCashRow39,realCashRow40,realCashRow41,realCashRow42,realCashRow43,realCashRow44,realCashRow45,realCashRow46,realCashRow47,realCashRow48,realCashRow49,realCashRow50,realCashRow51,realCashRow52,realCashRow53,realCashRow54,realCashRow55,realCashRow56,realCashRow57,realCashRow58,realCashRow59,realCashRow60,realCashRow61,realCashRow62,realCashRow63,realCashRow64,realCashRow65,realCashRow66,realCashRow67]

def seatsAt (i:ℕ) : List Cell :=
 (((seatSets[i/16]?).getD #[])[i%16]?).getD []
def readCash (i : ℕ) (s : Cell) : ℤ :=
 if i=0 then 0 else
   let block:=(realCashRows[i/12]?).getD #[]
   let rates:=(block[i%12]?).getD #[]
   (rates[s.val]?).getD 0
inductive Charge where
 | linear (bx byy cx cy : ℤ)
 | exactRow (roof : ℤ) (fees discounts : Array ℕ)
deriving Inhabited
structure Witness where
 inDomains : Array ℕ
 nextDomains : Array ℕ
 siteRow : ℕ
 tileRoof : ℕ
 books : Array Charge
 kind : ℕ
 children : List (ℕ×ℕ)
deriving Inhabited
def weightNumbers : Array ℤ := #[36,54,60,72,64,90,66,88,84,94,66,120,60,96,104,104,68,126,36,112,90,84,36,136,64,78,84,114,36,146,36,104,90,86,94,156]
def actualTotients : Array ℤ := #[0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6]
def actualAccount0 : Array (Witness) := #[⟨#[22,53,42,63,44,16,20,11,26,85,34,9,43,4,31,143,33,168,22,6,2,3,22,78,44,8,26,142,22,5,22,143,93,64,74,1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,168,0,0,0,0,0,78,0,0,0,0,0,5,0,0,0,0,0,1],812,813,#[.linear 0 0 0 0,.exactRow 0 #[779,0,0,0,0,0,0,0,0,0,0,0,782,0,0,783,0,0] #[780,0,0,0,0,0,781,0,0,0,0,0,0,0,0,0,784,0],.exactRow 0 #[785,0,0,0,0,0,0,0,0,0,0,0] #[0,0,0,0,0,0,0,0,0,0,0,0],.exactRow 0 #[786,0,0,787,0,0,0,790,0] #[0,0,0,788,0,0,789,791,0],.exactRow 0 #[792,0,0,0,793,0,0] #[618,0,0,0,618,0,0],.exactRow 0 #[336,337,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,794,0,795,0] #[0,0,0,0,0],.exactRow 0 #[0,796,0,0] #[0,797,0,798],.exactRow 0 #[0,0,0,0] #[0,0,0,0],.exactRow 0 #[799,800,0] #[0,0,0],.exactRow 0 #[801,0,0] #[802,0,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[803,0] #[780,804],.exactRow 0 #[805,806] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[807,808] #[0,0],.exactRow 0 #[809,811] #[810,0],.exactRow 0 #[0,0] #[0,0]],0,[]⟩,⟨#[22,53,49,63,47,16,20,12,26,85,36,9,45,4,31,144,33,168,22,6,86,94,22,78,47,8,26,142,22,5,22,144,95,64,75,1],#[22,53,42,63,44,16,20,11,26,85,34,9,43,4,31,143,33,168,22,6,2,3,22,78,44,8,26,142,22,5,22,143,93,64,74,1],777,778,#[.linear 0 0 0 0,.linear (-840) (-840) 0 0,.exactRow 0 #[751,0,0,0,0,0,752,0,0,0,753,0] #[0,0,0,0,0,0,0,0,0,0,0,0],.exactRow 0 #[69,0,0,0,0,0,755,0,0] #[0,754,0,380,0,0,0,380,0],.exactRow 0 #[756,0,0,0,758,0,0] #[757,0,0,0,759,0,0],.exactRow 0 #[616,617,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,729,0,761,0] #[0,0,760,0,762],.exactRow 0 #[763,0,0,0] #[384,0,0,0],.exactRow 0 #[0,0,0,0] #[0,0,0,0],.exactRow 0 #[764,765,0] #[0,0,0],.exactRow 0 #[766,767,769] #[0,768,770],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[771,772] #[0,0],.exactRow 0 #[773,774] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[0,0] #[0,0],.exactRow 0 #[775,776] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,1)]⟩]
def actualAccount1 : Array (Witness) := #[⟨#[23,53,49,64,48,16,20,12,26,98,36,9,45,4,31,149,33,168,23,6,86,94,23,78,48,8,26,148,23,5,23,149,95,64,75,1],#[22,53,49,63,47,16,20,12,26,85,36,9,45,4,31,144,33,168,22,6,86,94,22,78,47,8,26,142,22,5,22,144,95,64,75,1],749,750,#[.linear 0 0 0 0,.linear (-840) (-840) 0 0,.exactRow 0 #[721,0,0,0,0,0,722,0,0,0,723,0] #[0,0,0,0,0,0,0,0,0,0,0,0],.exactRow 0 #[0,725,0,553,0,0,0,553,0] #[724,0,0,0,0,0,0,0,0],.exactRow 0 #[726,382,0,0,728,0,0] #[727,0,0,0,727,0,0],.exactRow 0 #[616,617,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,729,730,731,732] #[0,0,0,0,0],.exactRow 0 #[733,734,0,734] #[0,0,0,0],.exactRow 0 #[0,0,0,0] #[0,0,0,0],.exactRow 0 #[735,0,0] #[736,0,0],.exactRow 0 #[737,738,739] #[0,0,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[740,741] #[0,0],.exactRow 0 #[742,743] #[0,744],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[745,745] #[746,746],.exactRow 0 #[747,748] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,2)]⟩,⟨#[23,56,50,64,48,16,21,12,26,98,57,9,46,82,31,149,33,168,23,6,88,100,23,78,48,33,26,148,23,5,23,149,95,64,75,1],#[23,53,49,64,48,16,20,12,26,98,36,9,45,4,31,149,33,168,23,6,86,94,23,78,48,8,26,148,23,5,23,149,95,64,75,1],719,720,#[.linear 0 0 0 0,.linear (-840) (-840) 0 0,.exactRow 0 #[611,0,687,0,0,0,688,0,0,0,690,0] #[237,0,0,0,0,0,689,0,0,0,0,0],.exactRow 0 #[691,692,0,693,0,0,694,695,0] #[0,0,0,0,0,0,0,0,0],.exactRow 0 #[0,0,0,613,0,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[616,617,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,697,699,0,700] #[696,698,458,0,0],.exactRow 0 #[701,702,0,703] #[0,0,0,0],.exactRow 0 #[704,0,705,0] #[0,0,0,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[611,707,709] #[706,708,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[0,711] #[710,712],.exactRow 0 #[713,715] #[714,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[716,716] #[0,0],.exactRow 0 #[717,718] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,3)]⟩]
def actualAccount2 : Array (Witness) := #[⟨#[39,38,38,65,58,16,37,15,104,10,41,9,55,81,31,83,65,168,39,128,105,102,39,78,58,33,104,83,39,5,39,83,102,65,97,1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,168,0,0,0,0,0,78,0,0,0,0,0,5,0,0,0,0,0,1],685,686,#[.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[647,0,648,0,0,0,650,0,651,0,652,0] #[0,0,649,0,0,0,387,0,0,0,526,0],.exactRow 0 #[653,654,0,655,0,0,656,655,0] #[0,0,0,0,0,0,0,0,0],.exactRow 0 #[657,658,0,0,657,0,659] #[611,0,0,0,611,0,0],.exactRow 0 #[437,0,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[647,660,661,663,664] #[0,0,662,0,0],.exactRow 0 #[665,667,0,668] #[666,0,0,0],.exactRow 0 #[669,0,671,0] #[670,0,0,0],.exactRow 0 #[672,0,0] #[0,0,0],.exactRow 0 #[536,674,675] #[673,0,676],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[677,679] #[678,0],.exactRow 0 #[680,681] #[0,682],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[683,684] #[0,0],.exactRow 0 #[653,653] #[0,0],.exactRow 0 #[0,0] #[0,0]],0,[]⟩,⟨#[40,56,54,64,58,16,38,13,104,98,57,9,58,149,31,149,33,168,40,6,104,101,40,78,58,33,104,148,40,5,40,149,102,64,92,1],#[23,56,50,64,48,16,21,12,26,98,57,9,46,82,31,149,33,168,23,6,88,100,23,78,48,33,26,148,23,5,23,149,95,64,75,1],645,646,#[.linear 0 0 0 0,.linear (-840) (-840) 0 0,.exactRow 0 #[598,0,599,0,0,0,601,0,602,0,603,0] #[0,0,600,0,0,0,0,0,0,0,604,0],.exactRow 0 #[605,606,0,608,0,0,609,608,0] #[0,607,0,0,0,0,0,0,0],.exactRow 0 #[610,612,0,613,610,0,614] #[611,0,0,0,611,0,615],.exactRow 0 #[616,617,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,619,620,622,623] #[618,143,621,0,624],.exactRow 0 #[0,626,0,627] #[625,0,0,0],.exactRow 0 #[628,0,630,0] #[629,0,631,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[610,632,634] #[0,633,635],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[636,638] #[637,0],.exactRow 0 #[639,641] #[640,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[642,643] #[0,0],.exactRow 0 #[255,644] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,4)]⟩]
def actualAccount3 : Array (Witness) := #[⟨#[59,58,58,62,24,16,51,14,104,98,60,9,58,7,79,76,68,168,59,31,108,117,59,78,24,65,104,128,59,5,59,76,106,66,15,1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,79,0,0,168,0,0,0,0,0,78,0,0,0,0,0,5,0,0,0,0,0,1],596,597,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 1120 (-1120) 0 0,.exactRow 0 #[0,574,0,575,0,0,0,575,0] #[0,0,0,0,0,0,0,0,0],.exactRow 0 #[454,0,0,0,0,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[576,577,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,578,579,0,451] #[0,0,580,0,0],.exactRow 0 #[581,582,0,583] #[0,0,0,0],.exactRow 0 #[584,0,585,0] #[0,0,0,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[586,587,589] #[0,588,590],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[173,0] #[0,0],.exactRow 0 #[591,0] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[592,593] #[0,0],.exactRow 0 #[594,595] #[0,0],.exactRow 0 #[0,0] #[0,0]],0,[]⟩,⟨#[59,58,58,62,24,16,51,14,104,98,60,9,58,7,79,129,68,168,59,31,108,117,59,78,24,65,104,74,59,5,59,129,106,66,15,1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,79,0,0,168,0,0,0,0,0,78,0,0,0,0,0,5,0,0,0,0,0,1],572,573,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 372 (-372) 0 0,.exactRow 0 #[551,552,0,553,0,0,0,553,0] #[0,0,0,0,0,0,0,0,0],.exactRow 0 #[454,0,0,0,0,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[554,555,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,0,556,0,451] #[0,0,557,0,0],.exactRow 0 #[558,559,0,560] #[0,0,0,0],.exactRow 0 #[561,0,562,0] #[0,0,0,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[563,565,567] #[564,566,568],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[173,0] #[0,0],.exactRow 0 #[380,0] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[569,569] #[0,0],.exactRow 0 #[570,571] #[0,0],.exactRow 0 #[0,0] #[0,0]],0,[]⟩]
def actualAccount4 : Array (Witness) := #[⟨#[59,58,58,65,58,16,58,15,104,99,57,9,58,84,31,84,65,168,59,128,106,102,59,78,58,65,104,84,59,5,59,84,102,65,123,1],#[39,38,38,65,58,16,37,15,104,10,41,9,55,81,31,83,65,168,39,128,105,102,39,78,58,33,104,83,39,5,39,83,102,65,97,1],549,550,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[519,520,0,521,0,0,523,523,0] #[0,0,0,522,0,0,0,0,0],.exactRow 0 #[524,525,0,0,527,0,528] #[0,526,0,0,0,0,529],.exactRow 0 #[437,0,0,0,0,0] #[0,0,0,0,0,0],.linear (-840) 840 (-1680) (-1680),.exactRow 0 #[530,531,0,532] #[0,0,0,0],.exactRow 0 #[533,0,534,0] #[0,0,0,0],.exactRow 0 #[535,0,0] #[0,0,0],.exactRow 0 #[536,537,538] #[0,0,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[539,541] #[540,0],.exactRow 0 #[542,543] #[0,544],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[545,546] #[0,522],.exactRow 0 #[547,548] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,5)]⟩,⟨#[59,58,58,65,58,16,58,15,104,99,57,9,58,136,31,136,65,168,59,79,106,102,59,78,58,65,104,136,59,5,59,136,102,65,123,1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,168,0,0,0,0,0,78,0,0,0,0,0,5,0,0,0,0,0,1],517,518,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[498,432,0,0,0,0,499,0,0] #[0,0,0,0,0,0,500,0,0],.exactRow 0 #[0,0,0,0,0,0,502] #[501,0,0,0,501,0,503],.exactRow 0 #[437,0,0,0,0,0] #[0,0,0,0,0,0],.linear (-4276) 10080 1756 7560,.exactRow 0 #[504,505,0,506] #[0,0,0,0],.exactRow 0 #[507,0,508,0] #[0,0,0,0],.exactRow 0 #[509,0,0] #[0,0,0],.exactRow 0 #[0,511,513] #[510,512,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[211,212] #[0,0],.exactRow 0 #[514,515] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[516,516] #[0,0],.exactRow 0 #[0,0] #[0,0],.exactRow 0 #[0,0] #[0,0]],0,[]⟩]
def actualAccount5 : Array (Witness) := #[⟨#[59,58,58,65,58,16,58,15,104,99,57,9,58,149,31,149,65,168,59,6,106,102,59,78,58,65,104,149,59,5,59,149,102,65,123,1],#[40,56,54,64,58,16,38,13,104,98,57,9,58,149,31,149,33,168,40,6,104,101,40,78,58,33,104,148,40,5,40,149,102,64,92,1],496,497,#[.linear 0 0 0 0,.linear (-840) (-840) 0 0,.linear (-840) (-1680) 0 0,.exactRow 0 #[468,470,0,471,0,0,0,472,0] #[469,0,0,0,0,0,472,0,0],.exactRow 0 #[473,474,0,0,476,0,477] #[0,475,0,0,0,0,478],.exactRow 0 #[437,0,0,0,0,0] #[0,0,0,0,0,0],.linear 0 840 (-2520) (-1680),.exactRow 0 #[438,479,0,480] #[0,0,0,0],.exactRow 0 #[481,0,482,0] #[0,0,0,0],.exactRow 0 #[483,0,0] #[0,0,0],.exactRow 0 #[484,485,486] #[0,0,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[487,488] #[0,0],.exactRow 0 #[489,490] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[491,492] #[0,0],.exactRow 0 #[493,495] #[494,255],.exactRow 0 #[0,0] #[0,0]],1,[(36,6)]⟩,⟨#[59,58,58,62,24,16,51,14,104,98,60,9,58,7,79,135,68,168,59,31,109,117,59,78,24,65,104,133,59,5,59,135,106,66,15,1],#[59,58,58,62,24,16,51,14,104,98,60,9,58,7,79,135,68,168,59,31,108,117,59,78,24,65,104,133,59,5,59,135,106,66,15,1],466,467,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[0,451,452,453,0,0,0,453,0] #[0,0,0,0,0,0,0,0,0],.exactRow 0 #[0,0,0,0,454,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[455,456,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,415,457,459,451] #[0,0,458,0,0],.exactRow 0 #[230,460,0,461] #[0,0,0,0],.exactRow 0 #[420,0,421,0] #[0,0,0,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[346,462,463] #[0,0,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[211,212] #[0,0],.exactRow 0 #[0,0] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[464,465] #[0,0],.exactRow 0 #[429,360] #[0,0],.exactRow 0 #[0,0] #[0,0]],29,[(29,8),(34,7)]⟩]
def actualAccount6 : Array (Witness) := #[⟨#[59,58,58,65,58,16,58,15,104,99,57,9,58,150,31,150,65,168,59,145,106,102,59,78,58,65,104,150,59,5,59,150,102,65,123,1],#[59,58,58,65,58,16,58,15,104,99,57,9,58,150,31,150,65,168,59,145,106,102,59,78,58,65,104,150,59,5,59,150,102,65,123,1],449,450,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[0,432,0,433,434,0,435,435,0] #[0,0,0,0,0,0,0,0,0],.exactRow 0 #[0,0,0,0,0,0,436] #[0,0,0,0,0,0,0],.exactRow 0 #[437,0,0,0,0,0] #[0,0,0,0,0,0],.linear 0 0 (-2520) (-2520),.exactRow 0 #[438,439,0,440] #[0,0,0,0],.exactRow 0 #[441,0,442,0] #[0,0,0,0],.exactRow 0 #[443,444,0] #[0,0,0],.exactRow 0 #[0,445,446] #[0,0,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[211,212] #[0,0],.exactRow 0 #[372,373] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[447,448] #[0,0],.exactRow 0 #[0,0] #[0,0],.exactRow 0 #[0,0] #[0,0]],21,[(6,11),(31,10),(34,9)]⟩,⟨#[59,58,58,64,58,16,52,14,104,98,60,9,58,7,79,135,68,168,59,31,109,117,59,78,58,65,104,134,59,5,59,135,106,66,30,1],#[59,58,58,62,24,16,51,14,104,98,60,9,58,7,79,135,68,168,59,31,109,117,59,78,24,65,104,133,59,5,59,135,106,66,15,1],430,431,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[332,218,0,409,0,0,410,409,0] #[69,0,0,0,0,0,0,0,0],.exactRow 0 #[0,0,0,412,0,0,0] #[411,0,0,0,411,0,413],.exactRow 0 #[336,337,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,415,416,417,340] #[414,0,0,0,0],.exactRow 0 #[230,418,0,419] #[0,0,0,0],.exactRow 0 #[420,0,421,0] #[0,0,0,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[346,422,423] #[0,0,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[173,0] #[0,0],.exactRow 0 #[424,425] #[0,426],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[427,428] #[0,0],.exactRow 0 #[429,360] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,12)]⟩]
def actualAccount7 : Array (Witness) := #[⟨#[59,58,58,62,58,17,35,25,87,98,58,74,58,80,31,144,65,168,59,6,90,96,59,78,58,65,91,144,59,5,59,144,96,65,89,1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,168,0,0,0,0,0,78,0,0,0,0,0,5,0,0,0,0,0,1],407,408,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 (-1680) 0 0,.exactRow 0 #[0,378,379,380,0,0,0,0,0] #[0,0,0,0,0,0,380,380,0],.exactRow 0 #[381,382,0,0,0,0,383] #[0,0,0,0,0,0,384],.exactRow 0 #[311,0,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[385,0,386,388,389] #[0,0,387,0,387],.exactRow 0 #[390,391,0,392] #[0,0,0,0],.exactRow 0 #[393,0,394,0] #[0,0,0,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[395,397,399] #[396,398,400],.exactRow 0 #[276,0,0] #[0,0,0],.exactRow 0 #[401,402] #[0,0],.exactRow 0 #[403,404] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[405,406] #[0,0],.exactRow 0 #[0,0] #[0,0],.exactRow 0 #[0,0] #[0,0]],0,[]⟩,⟨#[59,58,58,65,58,17,58,15,104,99,58,9,58,150,31,150,65,168,59,145,106,106,59,78,58,65,109,150,59,5,59,150,102,65,123,1],#[59,58,58,65,58,16,58,15,104,99,57,9,58,150,31,150,65,168,59,145,106,102,59,78,58,65,104,150,59,5,59,150,102,65,123,1],376,377,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[0,0,363,0,0,0,0,0,0] #[0,0,0,0,0,0,0,0,0],.exactRow 0 #[0,0,0,0,123,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[286,0,0,0,0,0] #[0,0,0,0,0,0],.linear 0 0 (-2520) (-2520),.exactRow 0 #[230,364,0,365] #[0,0,0,0],.exactRow 0 #[0,0,0,0] #[0,0,366,0],.exactRow 0 #[367,368,0] #[0,0,0],.exactRow 0 #[0,370,0] #[369,371,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[211,212] #[0,0],.exactRow 0 #[372,373] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[374,375] #[0,0],.exactRow 0 #[0,0] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,13)]⟩]
def actualAccount8 : Array (Witness) := #[⟨#[59,58,58,64,58,16,52,14,109,98,60,9,58,155,79,135,69,168,59,32,109,118,59,78,58,65,104,134,59,5,59,135,109,66,30,1],#[59,58,58,64,58,16,52,14,104,98,60,9,58,7,79,135,68,168,59,31,109,117,59,78,58,65,104,134,59,5,59,135,106,66,30,1],361,362,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[332,218,0,333,0,0,0,335,0] #[0,0,0,0,334,0,0,0,0],.exactRow 0 #[0,0,0,0,123,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[336,337,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,338,239,339,340] #[0,0,0,0,0],.exactRow 0 #[341,342,0,343] #[0,0,0,0],.exactRow 0 #[344,0,345,0] #[0,0,0,0],.exactRow 0 #[0,142,0] #[0,0,0],.exactRow 0 #[346,347,349] #[0,348,350],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[351,352] #[0,0],.exactRow 0 #[353,355] #[354,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[356,357] #[0,0],.exactRow 0 #[358,360] #[359,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,14)]⟩,⟨#[59,58,58,65,58,17,58,29,109,103,58,74,58,147,31,147,65,168,59,145,109,109,59,78,58,65,109,147,59,5,59,147,109,65,107,1],#[59,58,58,62,58,17,35,25,87,98,58,74,58,80,31,144,65,168,59,6,90,96,59,78,58,65,91,144,59,5,59,144,96,65,89,1],330,331,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[0,305,0,307,308,0,309,307,0] #[304,306,0,0,0,0,310,0,0],.exactRow 0 #[123,0,0,0,0,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[311,0,0,0,0,0] #[0,0,0,0,0,0],.linear (-4200) 4200 1680 1680,.exactRow 0 #[312,314,0,315] #[313,0,0,0],.exactRow 0 #[316,0,317,0] #[0,0,0,0],.exactRow 0 #[0,319,0] #[318,320,0],.exactRow 0 #[0,321,323] #[0,322,0],.exactRow 0 #[276,0,0] #[0,0,0],.exactRow 0 #[173,0] #[0,0],.exactRow 0 #[324,326] #[325,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[327,329] #[328,328],.exactRow 0 #[0,0] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,15)]⟩]
def actualAccount9 : Array (Witness) := #[⟨#[59,58,58,65,58,17,58,28,109,103,58,9,58,150,31,150,65,168,59,145,109,109,59,78,58,65,109,150,59,5,59,150,109,65,123,1],#[59,58,58,65,58,17,58,15,104,99,58,9,58,150,31,150,65,168,59,145,106,106,59,78,58,65,109,150,59,5,59,150,102,65,123,1],302,303,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 (-840) (-840),.exactRow 0 #[0,0,0,0,123,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[286,0,0,0,0,0] #[0,0,0,0,0,0],.linear 0 0 (-2520) (-2520),.exactRow 0 #[287,288,0,289] #[0,0,0,0],.exactRow 0 #[290,0,291,0] #[0,0,0,0],.exactRow 0 #[292,294,0] #[293,0,0],.exactRow 0 #[0,295,296] #[0,293,297],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[173,0] #[0,0],.exactRow 0 #[298,299] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[300,301] #[0,0],.exactRow 0 #[0,0] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,16)]⟩,⟨#[59,58,58,65,58,18,52,14,109,98,61,74,58,154,79,131,70,168,59,32,109,119,59,78,58,65,109,132,59,5,59,131,109,67,30,1],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,79,0,0,168,0,0,0,0,0,78,0,0,0,0,0,5,0,0,0,0,0,1],284,285,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[255,256,0,257,258,0,259,261,0] #[0,0,0,0,0,0,260,0,0],.exactRow 0 #[0,0,0,224,0,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[262,0,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,263,265,266,268] #[0,264,0,267,0],.exactRow 0 #[230,269,0,270] #[0,0,0,0],.exactRow 0 #[271,0,272,0] #[0,0,0,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[273,274,275] #[0,0,0],.exactRow 0 #[276,0,0] #[0,0,0],.exactRow 0 #[277,278] #[0,0],.exactRow 0 #[279,280] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[281,282] #[0,283],.exactRow 0 #[199,200] #[0,0],.exactRow 0 #[0,0] #[0,0]],0,[]⟩]
def actualAccount10 : Array (Witness) := #[⟨#[59,58,58,65,58,18,52,14,109,98,61,9,58,156,79,137,70,168,59,32,109,119,59,78,58,65,109,138,59,5,59,137,109,67,30,1],#[59,58,58,64,58,16,52,14,109,98,60,9,58,155,79,135,69,168,59,32,109,118,59,78,58,65,104,134,59,5,59,135,109,66,30,1],253,254,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.exactRow 0 #[0,218,0,219,220,0,221,223,0] #[217,0,0,0,0,0,222,0,0],.exactRow 0 #[0,0,0,224,0,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[225,0,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[0,226,227,228,229] #[0,0,0,0,0],.exactRow 0 #[230,231,0,233] #[0,232,0,0],.exactRow 0 #[234,0,235,0] #[0,0,0,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[236,238,239] #[237,0,0],.exactRow 0 #[240,0,0] #[0,0,0],.exactRow 0 #[241,242] #[0,0],.exactRow 0 #[243,245] #[244,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[246,248] #[247,0],.exactRow 0 #[249,251] #[250,252],.exactRow 0 #[0,0] #[0,0]],1,[(36,17)]⟩,⟨#[59,58,58,65,58,17,58,29,109,103,58,77,58,150,31,150,65,168,59,145,109,109,59,78,58,65,109,150,59,5,59,150,109,65,124,1],#[59,58,58,65,58,17,58,29,109,103,58,77,58,150,31,150,65,168,59,145,109,109,59,78,58,65,109,150,59,5,59,150,109,65,124,1],215,216,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 (-840) (-840),.exactRow 0 #[123,0,0,0,0,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[126,0,0,0,0,0] #[0,0,0,0,0,0],.linear 0 0 (-2520) (-2520),.exactRow 0 #[58,203,0,204] #[0,0,0,0],.exactRow 0 #[205,0,206,0] #[0,0,0,0],.exactRow 0 #[207,208,0] #[0,0,0],.exactRow 0 #[0,209,210] #[0,0,0],.exactRow 0 #[72,0,0] #[0,0,0],.exactRow 0 #[211,212] #[0,0],.exactRow 0 #[213,214] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[176,177] #[0,0],.exactRow 0 #[0,0] #[0,0],.exactRow 0 #[0,0] #[0,0]],13,[(11,19),(29,18)]⟩]
def actualAccount11 : Array (Witness) := #[⟨#[59,58,58,65,58,18,52,14,109,98,61,77,58,157,79,139,70,168,59,32,109,119,59,78,58,67,109,140,59,5,59,139,109,67,30,1],#[59,58,58,65,58,18,52,14,109,98,61,77,58,157,79,139,70,168,59,32,109,119,59,78,58,65,109,140,59,5,59,139,109,67,30,1],201,202,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 (-840) (-840),.exactRow 0 #[0,181,0,0,0,0,0] #[0,0,0,0,0,0,0],.exactRow 0 #[182,57,0,0,0,0] #[0,0,0,0,0,0],.exactRow 0 #[183,184,185,186,187] #[0,0,0,0,0],.exactRow 0 #[188,189,0,190] #[0,0,0,0],.exactRow 0 #[191,0,192,0] #[0,0,0,0],.exactRow 0 #[193,0,0] #[0,0,0],.exactRow 0 #[194,195,185] #[0,0,0],.exactRow 0 #[72,0,0] #[0,0,0],.exactRow 0 #[173,0] #[0,0],.exactRow 0 #[196,197] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[198,198] #[0,0],.exactRow 0 #[199,200] #[0,0],.exactRow 0 #[0,0] #[0,0]],13,[(11,21),(29,20)]⟩,⟨#[59,58,58,65,58,17,58,29,109,103,58,77,58,150,31,150,65,168,59,145,109,109,59,78,58,65,109,150,59,5,59,150,109,120,158,1],#[59,58,58,65,58,17,58,29,109,103,58,77,58,150,31,150,65,168,59,145,109,109,59,78,58,65,109,150,59,5,59,150,109,65,124,1],179,180,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 (-840) (-840),.exactRow 0 #[0,0,0,0,0,0,170] #[0,0,0,0,0,0,171],.exactRow 0 #[126,0,0,0,0,0] #[0,0,0,0,0,0],.linear 0 0 (-2520) (-2520),.exactRow 0 #[58,127,0,128] #[0,0,0,0],.exactRow 0 #[0,0,0,0] #[0,0,0,0],.exactRow 0 #[129,0,0] #[0,0,0],.exactRow 0 #[0,0,172] #[0,0,0],.exactRow 0 #[72,0,0] #[0,0,0],.exactRow 0 #[173,0] #[0,0],.exactRow 0 #[174,175] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[176,177] #[0,0],.exactRow 0 #[0,0] #[0,178],.exactRow 0 #[0,0] #[0,0]],1,[(36,22)]⟩]
def actualAccount12 : Array (Witness) := #[⟨#[59,58,58,71,58,19,52,27,111,98,61,77,58,159,79,140,70,168,59,130,109,119,59,78,58,73,114,140,59,5,59,140,110,67,113,1],#[59,58,58,65,58,18,52,14,109,98,61,77,58,157,79,139,70,168,59,32,109,119,59,78,58,67,109,140,59,5,59,139,109,67,30,1],168,169,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 (-840) (-840),.exactRow 0 #[0,0,0,142,0,0,144] #[0,0,0,143,0,0,0],.exactRow 0 #[145,147,0,0,0,0] #[146,0,0,0,0,0],.linear (-1344) 1344 (-1176) (-1176),.exactRow 0 #[148,149,0,150] #[0,43,0,0],.exactRow 0 #[151,0,153,0] #[152,0,69,0],.exactRow 0 #[154,155,0] #[0,0,0],.exactRow 0 #[156,157,158] #[0,0,0],.exactRow 0 #[72,0,0] #[0,0,0],.exactRow 0 #[0,159] #[0,0],.exactRow 0 #[160,162] #[161,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[163,164] #[0,165],.exactRow 0 #[166,167] #[0,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,23)]⟩,⟨#[59,58,58,71,58,17,58,29,119,103,58,77,58,152,31,150,71,168,59,145,109,120,59,78,58,71,115,150,59,5,59,150,109,120,165,1],#[59,58,58,65,58,17,58,29,109,103,58,77,58,150,31,150,65,168,59,145,109,109,59,78,58,65,109,150,59,5,59,150,109,120,158,1],140,141,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 (-840) (-840),.exactRow 0 #[123,0,0,0,0,0,124] #[0,0,0,0,0,0,125],.exactRow 0 #[126,0,0,0,0,0] #[0,0,0,0,0,0],.linear 0 0 (-2520) (-2520),.exactRow 0 #[58,127,0,128] #[0,0,0,0],.exactRow 0 #[0,0,0,0] #[0,0,0,0],.exactRow 0 #[129,0,0] #[0,0,0],.exactRow 0 #[0,130,0] #[0,0,0],.exactRow 0 #[72,0,0] #[0,0,0],.exactRow 0 #[131,132] #[0,133],.exactRow 0 #[0,0] #[134,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[135,136] #[0,0],.exactRow 0 #[137,139] #[138,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,24)]⟩]
def actualAccount13 : Array (Witness) := #[⟨#[59,58,58,72,71,125,71,29,112,160,71,77,71,162,79,141,122,168,59,137,162,120,59,78,71,122,121,140,59,5,59,141,161,127,162,1],#[59,58,58,71,58,19,52,27,111,98,61,77,58,159,79,140,70,168,59,130,109,119,59,78,58,73,114,140,59,5,59,140,110,67,113,1],121,122,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 (-840) (-840),.linear 0 0 (-1680) (-1680),.exactRow 0 #[90,92,0,0,0,0] #[91,0,0,0,0,0],.linear (-1344) 1344 (-1176) (-1176),.exactRow 0 #[93,94,0,96] #[0,95,0,97],.exactRow 0 #[98,0,99,0] #[0,0,0,0],.exactRow 0 #[100,102,0] #[101,103,0],.exactRow 0 #[104,105,106] #[0,0,0],.exactRow 0 #[72,0,0] #[0,0,0],.exactRow 0 #[107,109] #[108,110],.exactRow 0 #[111,113] #[112,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[114,116] #[115,115],.exactRow 0 #[117,119] #[118,120],.exactRow 0 #[0,0] #[0,0]],1,[(36,25)]⟩,⟨#[59,58,71,122,71,165,71,29,126,164,71,77,71,165,31,151,122,168,59,146,165,120,59,78,71,122,116,151,59,5,59,153,165,166,165,1],#[59,58,58,71,58,17,58,29,119,103,58,77,58,152,31,150,71,168,59,145,109,120,59,78,58,71,115,150,59,5,59,150,109,120,165,1],88,89,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 (-840) (-840),.linear 0 0 (-1680) (-1680),.exactRow 0 #[55,57,0,0,0,0] #[56,0,0,0,0,0],.linear 0 0 (-2520) (-2520),.exactRow 0 #[58,59,0,60] #[0,0,0,61],.exactRow 0 #[62,0,0,0] #[63,0,64,0],.exactRow 0 #[65,0,0] #[66,67,0],.exactRow 0 #[68,0,70] #[69,0,71],.exactRow 0 #[72,0,0] #[0,0,0],.exactRow 0 #[73,75] #[74,76],.exactRow 0 #[77,79] #[78,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[80,82] #[81,83],.exactRow 0 #[84,86] #[85,87],.exactRow 0 #[0,0] #[0,0]],1,[(36,26)]⟩]
def actualAccount14 : Array (Witness) := #[⟨#[163,163,163,163,163,163,163,163,163,163,163,163,163,163,79,163,163,168,163,163,163,163,163,78,163,163,163,163,163,5,163,163,163,163,163,1],#[59,58,58,72,71,125,71,29,112,160,71,77,71,162,79,141,122,168,59,137,162,120,59,78,71,122,121,140,59,5,59,141,161,127,162,1],53,54,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 480 (-480) 0 0,.linear 0 0 (-840) (-840),.linear 0 0 (-1680) (-1680),.exactRow 0 #[28,29,0,0,0,0] #[2,30,0,0,0,0],.linear (-1920) 1200 (-600) (-1320),.linear 3360 (-4080) 0 1440,.exactRow 0 #[31,0,33,0] #[32,0,34,0],.exactRow 0 #[35,37,0] #[36,38,0],.linear (-1440) 720 (-2760) (-3480),.exactRow 0 #[39,0,0] #[0,0,0],.exactRow 0 #[40,42] #[41,43],.exactRow 0 #[44,45] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[46,48] #[47,49],.exactRow 0 #[50,52] #[51,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,27)]⟩,⟨#[167,167,167,167,167,167,167,167,167,167,167,167,167,167,31,167,167,168,167,167,167,167,167,78,167,167,167,167,167,5,167,167,167,167,167,1],#[59,58,71,122,71,165,71,29,126,164,71,77,71,165,31,151,122,168,59,146,165,120,59,78,71,122,116,151,59,5,59,153,165,166,165,1],26,27,#[.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 0 0,.linear 0 0 (-840) (-840),.linear 0 0 (-1680) (-1680),.exactRow 0 #[1,3,0,0,0,0] #[2,4,0,0,0,0],.linear 0 0 (-2520) (-2520),.linear 4032 (-4032) 1344 1344,.exactRow 0 #[5,0,7,0] #[6,0,8,0],.exactRow 0 #[9,11,0] #[10,12,0],.linear 0 0 (-4200) (-4200),.exactRow 0 #[13,0,0] #[0,0,0],.exactRow 0 #[14,16] #[15,0],.exactRow 0 #[17,18] #[0,0],.exactRow (-13440) #[0,0] #[0,0],.exactRow 0 #[19,21] #[20,22],.exactRow 0 #[23,25] #[24,0],.exactRow 0 #[0,0] #[0,0]],1,[(36,28)]⟩]
def actualAccounts : Array (Array (Witness)) := #[actualAccount0,actualAccount1,actualAccount2,actualAccount3,actualAccount4,actualAccount5,actualAccount6,actualAccount7,actualAccount8,actualAccount9,actualAccount10,actualAccount11,actualAccount12,actualAccount13,actualAccount14]

def account (i:ℕ) : Witness :=
 (((actualAccounts[i/2]?).getD #[])[i%2]?).getD default
def possible (ids:Array ℕ) (i:Cell) : List Cell := seatsAt ((ids[i.val]?).getD 0)
def cashAt (ids:Array ℕ) (d:ℕ) (i s:Cell) : ℤ :=
 readCash ((ids[(i.val+1)/d-1]?).getD 0) s
def Charge.fee : Charge → ℕ → Cell → Cell → ℤ
 | .linear x y _ _,_,_,s => x*center row s+y*center col s
 | .exactRow _ a _,d,i,s=>cashAt a d i s
def Charge.discount : Charge → ℕ → Cell → Cell → ℤ
 | .linear _ _ _ _,_,_,_=>0
 | .exactRow _ _ a,d,i,s=>cashAt a d i s
def Charge.upperMoney : Charge → ℤ
 | .linear _ _ x y=>x+y
 | .exactRow u _ _=>u
def cardAt (w:Witness)(d:ℕ) := (w.books[d-1]?).getD default
def numberWeight (i:Cell) := (weightNumbers[i.val]?).getD 0
def numberPhi (d:ℕ) : ℤ := (actualTotients[d]?).getD 0
set_option maxHeartbeats 12000000 in
theorem weightExact : ∀ i:Cell,numberWeight i=wt i := by decide +kernel
theorem phiAll : ∀ a : Fin 18, numberPhi (a.val+1) = ((a.val+1).totient : ℤ) := by decide +kernel
theorem phiExact (d:ℕ) (hd:d ∈ Icc 1 18) : numberPhi d = (d.totient:ℤ) := by
 have b:=Finset.mem_Icc.mp hd
 let a : Fin 18 := ⟨d-1,by omega⟩
 have idd : a.val+1=d := by change d-1+1=d;omega
 simpa only [idd] using phiAll a
def X (s:Cell) := center row s
def Y (s:Cell) := center col s
def Fits (w:Witness) (q:Equiv.Perm Cell) := ∀i,q i ∈ possible w.inDomains i
def Survives (w:Witness) (q:Equiv.Perm Cell) := ∀i,q i ∈ possible w.nextDomains i
def localMoney (w:Witness) (i s:Cell) : ℤ :=
 420*numberWeight i*radial s - readCash w.siteRow s -
   ∑ d ∈ Icc 1 18, if d∣i.val+1 then (cardAt w d).fee d i s else 0
def localDiscount (w:Witness) (d:ℕ) (i s:Cell) : ℤ :=
 if d∣i.val+1 then (cardAt w d).discount d i s else 0
def groupMoney (w:Witness) (d:ℕ) (q:Equiv.Perm Cell) : ℤ :=
 (∑ i∈members d,(cardAt w d).fee d i (q i)) -420*cost q d
def grand (w:Witness) : ℤ :=
 (∑ s:Cell,readCash w.siteRow s)+(∑ i:Cell,readCash w.tileRoof i)+
 ∑ d∈Icc 1 18,(cardAt w d).upperMoney
theorem moneyIdentity (w:Witness) (q:Equiv.Perm Cell) :
 420*registered q =
 (∑s:Cell,readCash w.siteRow s)+(∑i:Cell,localMoney w i (q i))+
 ∑d∈Icc 1 18,groupMoney w d q := by
 have cross : (∑ i:Cell,∑ d∈Icc 1 18,
       if d∣i.val+1 then (cardAt w d).fee d i (q i) else 0) =
      ∑d∈Icc 1 18,∑i∈members d,(cardAt w d).fee d i (q i) := by
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro d hd
   rw [members,Finset.sum_filter]
 have scaleRow : 420*(∑ i:Cell,wt i*radial (q i))=∑ i:Cell,420*wt i*radial (q i) := by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   ring
 rw [physicalEnergy,mul_sub,scaleRow,Finset.mul_sum]
 simp only [localMoney,groupMoney,Finset.sum_sub_distrib,weightExact,
   Equiv.sum_comp q (readCash w.siteRow),cross]
 ring

theorem listTotal (d:ℕ) (f:Cell → ℤ) :
    ((multipleList d).map f).sum = ∑ i ∈ members d,f i := by
 rw [←genuineList d,List.sum_toFinset _ (genuineNodup d)]

def axisCheck (d m:ℕ) (slope roof:ℤ) : Bool :=
 (List.range (5*m+1)).all (fun n=>
   let coordinate:ℤ:=2*(n:ℤ)-5*(m:ℤ)
   decide (slope*coordinate-420*numberPhi d*coordinate^2 ≤ roof))
theorem axisLimit (d:ℕ) (slope roof:ℤ) (a:Cell → ℕ) (bound:∀s,a s < 6)
 (q:Equiv.Perm Cell) (pass:axisCheck d (multipleList d).length slope roof=true) :
 slope*(∑ i ∈ members d,center a (q i))-
 420*numberPhi d*(∑ i ∈ members d,center a (q i))^2 ≤ roof := by
 let ls:=multipleList d
 let n:=(ls.map (fun i=>a (q i))).sum
 have small:n ≤ 5*ls.length:=coordinateTotalBound a bound q ls
 have tt:=List.all_eq_true.mp pass n (List.mem_range.mpr (by change n < 5*ls.length+1;omega))
 have result:slope*(2*(n:ℤ)-5*(ls.length:ℤ))-
   420*numberPhi d*(2*(n:ℤ)-5*(ls.length:ℤ))^2 ≤ roof:=of_decide_eq_true tt
 have total : (∑ i ∈ members d,center a (q i))=2*(n:ℤ)-5*(ls.length:ℤ) := by
   rw [←listTotal d (fun i=>center a (q i))]
   exact actualCenteredSum a q ls
 simpa only [total] using result

/-- All occupied members of one actual divisor group are checked and only
injectively placed tuples of real chairs are relevant. The running maximum
verifies every optional single-tile discount in that group in one pass. -/
structure SeatDebit where
 seat : Cell
 xx : ℤ
 yy : ℤ
 rent : ℤ
 bonus : ℤ
def trueDebit (d:ℕ)(c:Charge)(i s:Cell) : SeatDebit :=
 ⟨s,X s,Y s,c.fee d i s,c.discount d i s⟩
def actualMenu (w:Witness)(d:ℕ)(c:Charge)(i:Cell) : List SeatDebit :=
 (possible w.inDomains i).map (trueDebit d c i)
abbrev ChargeTail := List Cell → ℤ → ℤ → ℤ → ℤ → Bool
def payOne (menu: List SeatDebit) (future:ChargeTail) : ChargeTail :=
 fun used x y paid extra => menu.all (fun a =>
   (decide (a.seat ∈ used)) ||
   future (a.seat :: used) (x+a.xx) (y+a.yy) (paid+a.rent) (max extra a.bonus))
def exactWalk (w:Witness)(d:ℕ)(c:Charge)(ls:List Cell) : ChargeTail :=
 ((ls.map (actualMenu w d c)).foldr payOne
    (fun _ x y paid extra => decide (paid+extra-420*numberPhi d*(x^2+y^2) ≤ c.upperMoney)))
theorem actualTuple (w:Witness)(d:ℕ)(c:Charge)(q:Equiv.Perm Cell)(fit:Fits w q)
  (ls:List Cell) (used:List Cell) (x y paid ceiling piece:ℤ)
  (different:ls.Nodup) (fresh:∀j ∈ ls,q j ∉ used)
  (inbound:piece ≤ ceiling ∨ ∃ j ∈ ls,piece ≤ c.discount d j (q j))
  (ok:exactWalk w d c ls used x y paid ceiling=true) :
  paid+(ls.map (fun j=>c.fee d j (q j))).sum+piece -
   420*numberPhi d*((x+(ls.map (fun j=>X (q j))).sum)^2+
                    (y+(ls.map (fun j=>Y (q j))).sum)^2) ≤ c.upperMoney := by
 induction ls generalizing used x y paid ceiling with
 | nil =>
   have h:piece ≤ ceiling:=by simpa using inbound
   have b:paid+ceiling-420*numberPhi d*(x^2+y^2) ≤ c.upperMoney:=of_decide_eq_true ok
   simp only [List.map_nil,List.sum_nil,add_zero]
   omega
 | cons i ls ih =>
   have ni:q i ∉ used:=fresh i (by simp)
   -- Read the actual menu entry at the seat occupied by this label. No
   -- equality between two intensionally different decision procedures is used.
   change payOne (actualMenu w d c i) (exactWalk w d c ls) used x y paid ceiling = true at ok
   unfold payOne at ok
   let item : SeatDebit := trueDebit d c i (q i)
   have present : item ∈ actualMenu w d c i := List.mem_map.mpr ⟨q i, fit i, rfl⟩
   have b := List.all_eq_true.mp ok item present
   have go : exactWalk w d c ls ((q i)::used) (x+X (q i)) (y+Y (q i))
       (paid+c.fee d i (q i)) (max ceiling (c.discount d i (q i)))=true := by
     rcases Bool.or_eq_true_iff.mp b with occupied | permitted
     · have forbidden : item.seat ∈ used := of_decide_eq_true occupied
       exact False.elim (ni forbidden)
     · exact permitted
   obtain ⟨notmem,nodup⟩:=List.nodup_cons.mp different
   have tailFresh (j:Cell)(mem:j ∈ ls) : q j ∉ q i::used := by
     intro z
     rcases List.mem_cons.mp z with e|e
     · exact notmem ((q.injective e) ▸ mem)
     · exact fresh j (List.mem_cons_of_mem _ mem) e
   have carry : piece ≤ max ceiling (c.discount d i (q i)) ∨
          ∃ j ∈ ls,piece ≤ c.discount d j (q j) := by
     rcases inbound with v|⟨j,hj,hv⟩
     · exact Or.inl (v.trans (le_max_left _ _))
     · rcases List.mem_cons.mp hj with e|e
       · subst j;exact Or.inl (hv.trans (le_max_right _ _))
       · exact Or.inr ⟨j,e,hv⟩
   have bound:=ih ((q i)::used) (x+X (q i)) (y+Y (q i)) (paid+c.fee d i (q i))
      (max ceiling (c.discount d i (q i))) nodup tailFresh carry go
   simpa only [List.map_cons,List.sum_cons,add_assoc] using bound


def physicalOrder (w:Witness) (d:ℕ) : List Cell :=
 List.insertionSort (fun i j:Cell => (possible w.inDomains i).length ≤ (possible w.inDomains j).length) (multipleList d)
theorem physicalPerm (w:Witness)(d:ℕ) : (physicalOrder w d).Perm (multipleList d) :=
 List.perm_insertionSort _ _
theorem physicalTotal (w:Witness)(d:ℕ)(f:Cell → ℤ) :
 ((physicalOrder w d).map f).sum=∑i ∈ members d,f i :=
 ((physicalPerm w d).map f).sum_eq.trans (listTotal d f)
def checkGroup (w:Witness)(d:ℕ) : Bool :=
 match cardAt w d with
 | .linear bx byy cx cy=>axisCheck d (multipleList d).length bx cx &&
                          axisCheck d (multipleList d).length byy cy
 | .exactRow cap fs ds =>exactWalk w d (.exactRow cap fs ds) (physicalOrder w d) [] 0 0 0 0
theorem verifiedGroup (w:Witness)(d:ℕ)(hd:d ∈ Icc 1 18)
 (ok:checkGroup w d=true)(q:Equiv.Perm Cell)(fit:Fits w q)(i:Cell) :
 groupMoney w d q + localDiscount w d i (q i) ≤ (cardAt w d).upperMoney := by
 cases e:cardAt w d with
 | linear bx byy cx cy =>
   have a:axisCheck d (multipleList d).length bx cx=true ∧
          axisCheck d (multipleList d).length byy cy=true:=by
     simpa only [checkGroup,e,Bool.and_eq_true_iff] using ok
   have br (s:Cell) : row s < 6:=by have:=s.isLt;unfold row;omega
   have bc (s:Cell) : col s < 6:=Nat.mod_lt _ (by decide)
   have ax:=axisLimit d bx cx row br q a.1
   have ay:=axisLimit d byy cy col bc q a.2
   rw [phiExact d hd] at ax ay
   unfold groupMoney localDiscount
   simp only [e,Charge.fee,Charge.discount,Charge.upperMoney,ite_self,add_zero,
     Finset.sum_add_distrib,←Finset.mul_sum,X,Y,cost]
   linarith only [ax,ay]
 | exactRow cap fees discounts =>
   let c:=Charge.exactRow cap fees discounts
   have valid:exactWalk w d c (physicalOrder w d) [] 0 0 0 0=true:=by
     simpa only [checkGroup,e,c] using ok
   have claim : localDiscount w d i (q i) ≤ 0 ∨
     ∃ j ∈ physicalOrder w d,localDiscount w d i (q i) ≤ c.discount d j (q j) := by
     by_cases h:d ∣ i.val+1
     · right;refine ⟨i,?_,?_⟩
       · apply (physicalPerm w d).mem_iff.mpr
         simp [multipleList,h]
       · simp [localDiscount,h,e,c]
     · left;simp [localDiscount,h]
   have b:=actualTuple w d c q fit (physicalOrder w d) [] 0 0 0 0 _ ((physicalPerm w d).nodup_iff.mpr (genuineNodup d))
      (by simp) claim valid
   simp only [physicalTotal,zero_add,phiExact d hd] at b
   unfold groupMoney
   rw [e]
   dsimp only [c] at b
   simp only [cost,X,Y] at *
   linarith only [b]

def exactKeys : Array (List ℕ) := #[[1],[1,2],[1,3],[1,2,4],[1,5],[1,2,3,6],[1,7],[1,2,4,8],[1,3,9],[1,2,5,10],[1,11],[1,2,3,4,6,12],[1,13],[1,2,7,14],[1,3,5,15],[1,2,4,8,16],[1,17],[1,2,3,6,9,18],[1],[1,2,4,5,10],[1,3,7],[1,2,11],[1],[1,2,3,4,6,8,12],[1,5],[1,2,13],[1,3,9],[1,2,4,7,14],[1],[1,2,3,5,6,10,15],[1],[1,2,4,8,16],[1,3,11],[1,2,17],[1,5,7],[1,2,3,4,6,9,12,18]]
def keys (i:Cell) : List ℕ := (exactKeys[i.val]?).getD []
theorem keysMeet : ∀ i:Cell, (keys i).toFinset = (Icc 1 18).filter (fun d => d ∣ i.val + 1) ∧ (keys i).Nodup := by decide +kernel
def divisorsUsed : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
theorem allDivisors : divisorsUsed.toFinset = Icc 1 18 ∧ divisorsUsed.Nodup := by decide +kernel
theorem selectedTotal (i:Cell) (g:ℕ → ℤ) :
 ((keys i).map g).sum = ∑ d ∈ Icc 1 18, if d ∣ i.val+1 then g d else 0 := by
 rw [← List.sum_toFinset g (keysMeet i).2, (keysMeet i).1, Finset.sum_filter]
theorem allDivisorTotal (g:ℕ → ℤ) : (divisorsUsed.map g).sum = ∑ d ∈ Icc 1 18, g d := by
 rw [← List.sum_toFinset g allDivisors.2, allDivisors.1]
theorem allCellTotal (g:Cell → ℤ) : ((List.finRange 36).map g).sum = ∑ i:Cell,g i := by
 rw [← List.sum_toFinset g (List.nodup_finRange _), List.toFinset_finRange]
def spend (w:Witness) (i s:Cell) : ℤ :=
 420*numberWeight i*radial s - readCash w.siteRow s - ((keys i).map (fun d => (cardAt w d).fee d i s)).sum
theorem spendReally (w:Witness)(i s:Cell) : spend w i s=localMoney w i s := by
 unfold spend localMoney
 rw [selectedTotal]
def rebate (w:Witness)(i s:Cell) : ℤ :=
 ((keys i).map (fun d => (cardAt w d).discount d i s)).sum
theorem rebateReally (w:Witness)(i s:Cell) : rebate w i s = ∑ d ∈ Icc 1 18,localDiscount w d i s := by
 unfold rebate localDiscount
 rw [selectedTotal]
def realRoof (w:Witness) : ℤ :=
 ((List.finRange 36).map (readCash w.siteRow)).sum + ((List.finRange 36).map (readCash w.tileRoof)).sum +
 (divisorsUsed.map (fun d => (cardAt w d).upperMoney)).sum
theorem realRoofReally (w:Witness) : realRoof w=grand w := by
 unfold realRoof grand
 rw [allCellTotal,allCellTotal,allDivisorTotal]
def checkAllGroups (w:Witness) : Bool := (List.range 18).all (fun n=>checkGroup w (n+1))
def rowsOK (w:Witness) : Bool :=
 (List.finRange 36).all (fun i=>(possible w.inDomains i).all
   (fun s=>decide (spend w i s ≤ readCash w.tileRoof i)))
def upperAt (w:Witness) (cap:ℤ)(i s:Cell) : ℤ :=
 cap-(readCash w.tileRoof i-localMoney w i s)-
    ∑ d ∈ Icc 1 18,localDiscount w d i s
def omittedPrices (w:Witness) : Bool :=
 let total:=realRoof w
 (List.finRange 36).all (fun i=>(possible w.inDomains i).all (fun s=>
   if s ∈ possible w.nextDomains i then true else decide
      (total - (readCash w.tileRoof i-spend w i s) - rebate w i s ≤ 420*85400)))
theorem cappedAt (w:Witness) (groups:checkAllGroups w=true) (rowProof:rowsOK w=true)
  (q:Equiv.Perm Cell)(fit:Fits w q)(i:Cell) :
 420*registered q ≤ upperAt w (grand w) i (q i) := by
 have eachRow (j:Cell) : 0 ≤ readCash w.tileRoof j-localMoney w j (q j) := by
   have b:=List.all_eq_true.mp (List.all_eq_true.mp rowProof j (List.mem_finRange _)) (q j) (fit j)
   have hb : spend w j (q j) ≤ readCash w.tileRoof j := of_decide_eq_true b
   exact sub_nonneg.mpr (by simpa only [spendReally] using hb)
 have gap:=Finset.single_le_sum
   (fun (j:Cell) (_:j ∈ (univ:Finset Cell))=>eachRow j) (Finset.mem_univ i)
 rw [Finset.sum_sub_distrib] at gap
 have one (d:ℕ)(hd:d ∈ Icc 1 18):
    groupMoney w d q ≤ (cardAt w d).upperMoney-localDiscount w d i (q i) := by
   have ran:=Finset.mem_Icc.mp hd
   have b:=List.all_eq_true.mp groups (d-1) (List.mem_range.mpr (by omega))
   have ed:d-1+1=d:=by omega
   apply le_sub_iff_add_le.mpr
   exact verifiedGroup w d hd (by simpa only [ed] using b) q fit i
 have all:=Finset.sum_le_sum (s:=Icc 1 18) one
 rw [Finset.sum_sub_distrib] at all
 rw [moneyIdentity w q];unfold upperAt grand
 omega
theorem nextDomain (w:Witness)(groups:checkAllGroups w=true)(rows:rowsOK w=true)
 (prices:omittedPrices w=true)(q:Equiv.Perm Cell)(fit:Fits w q)(big:85400 < registered q) :
 Survives w q := by
 intro i
 by_contra ng
 have z:=List.all_eq_true.mp (List.all_eq_true.mp prices i (List.mem_finRange _)) (q i) (fit i)
 have b:upperAt w (grand w) i (q i) ≤ 420*85400:= by
   have b' : realRoof w - (readCash w.tileRoof i - spend w i (q i)) - rebate w i (q i) ≤ 420*85400 :=
     of_decide_eq_true (by simpa only [if_neg ng] using z)
   simpa only [upperAt, realRoofReally, spendReally, rebateReally] using b' 
 have c:=cappedAt w groups rows q fit i
 omega

def Agree (q:Equiv.Perm Cell) : Option (Cell×Cell) → Prop
 | none=>True
 | some (i,s)=>q i=s
def mayUse (pick:Option (Cell×Cell)) (i s:Cell) : Bool :=
 match pick with
 | none=>true
 | some (t,u)=>if i=t then decide (s=u) else decide (s ≠ u)
theorem reallyMay (pick:Option (Cell×Cell))(q:Equiv.Perm Cell)(agree:Agree q pick)(i:Cell) :
 mayUse pick i (q i)=true := by
 cases pick with
 | none=>rfl
 | some pair=>
   obtain ⟨t,u⟩:=pair
   have eq:q t=u:=agree
   by_cases e:i=t
   · subst i;simp [mayUse,eq]
   · have ne:q i ≠ u:=fun v=>e (q.injective (v.trans eq.symm))
     simp [mayUse,e,ne]
def nextSeats (w:Witness)(pick:Option (Cell×Cell))(i:Cell) :=
 (possible w.nextDomains i).filter (mayUse pick i)
theorem coveredByNext (w:Witness)(pick:Option (Cell×Cell))(q:Equiv.Perm Cell)
 (surv:Survives w q)(agree:Agree q pick)(i:Cell) : q i ∈ nextSeats w pick i :=
 List.mem_filter.mpr ⟨surv i,reallyMay pick q agree i⟩
def impossibleSeats (w:Witness)(pick:Option (Cell×Cell)) : Bool :=
 (List.finRange 36).any (fun i=>decide (nextSeats w pick i=[]))
theorem impossibleMeansNoBoard (w:Witness)(pick:Option (Cell×Cell))
 (test:impossibleSeats w pick=true)(q:Equiv.Perm Cell)(surv:Survives w q)(agree:Agree q pick) :
 False := by
 obtain ⟨i,_,empty⟩:=List.any_eq_true.mp test
 have b:=coveredByNext w pick q surv agree i
 have e:nextSeats w pick i=[]:=of_decide_eq_true empty
 simp [e] at b
def nextBoxFits (w:Witness)(pick:Option (Cell×Cell))(v:Witness) : Bool :=
 (List.finRange 36).all (fun i=>(nextSeats w pick i).all (fun s=>decide (s ∈ possible v.inDomains i)))
theorem nextBoxFollows (w:Witness)(pick:Option (Cell×Cell))(v:Witness)
 (ok:nextBoxFits w pick v=true)(q:Equiv.Perm Cell)(surv:Survives w q)(agree:Agree q pick) : Fits v q := by
 intro i
 exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_finRange _))
     (q i) (coveredByNext w pick q surv agree i))
def destination (w:Witness)(k:ℕ) : Option ℕ :=
 (w.children.find? (fun p=>decide (p.1=k))).map Prod.snd
def pickedSeatKey : Option (Cell × Cell) → ℕ
 | none => 36
 | some entry => entry.2.val
def afterChoice (w:Witness)(index:ℕ)(pick:Option (Cell × Cell)) : Option ℕ → Bool
 | none => false
 | some 0 => impossibleSeats w pick
 | some (n+1) => decide (n < index) && nextBoxFits w pick (account n)
def follow (w:Witness)(index:ℕ)(pick:Option (Cell × Cell)) : Bool :=
 afterChoice w index pick (destination w (pickedSeatKey pick))
def chartSound (w:Witness) := ∀q:Equiv.Perm Cell,Fits w q → registered q ≤ 85400
theorem followSound (w:Witness)(index:ℕ)(pick:Option (Cell×Cell))
 (passed:follow w index pick=true) (previous:∀n,n < index → chartSound (account n))
 (q:Equiv.Perm Cell)(surv:Survives w q)(agree:Agree q pick) : registered q ≤ 85400 := by
 unfold follow at passed
 cases e : destination w (pickedSeatKey pick) with
 | none =>
   have impossible : false = true := by simpa only [e,afterChoice] using passed
   cases impossible
 | some t =>
   cases t with
   | zero =>
     have empty : impossibleSeats w pick = true := by simpa only [e,afterChoice] using passed
     exact False.elim (impossibleMeansNoBoard w pick empty q surv agree)
   | succ n =>
     have yes : (decide (n < index) && nextBoxFits w pick (account n)) = true := by
       simpa only [e,afterChoice] using passed
     rcases Bool.and_eq_true_iff.mp yes with ⟨ord,coverage⟩
     exact previous n (of_decide_eq_true ord) q (nextBoxFollows w pick _ coverage q surv agree)
def picked (n:ℕ) : Cell := ⟨n%36,by omega⟩
def routesOK (index:ℕ)(w:Witness) : Bool :=
 match w.kind with
 | 0=>impossibleSeats w none
 | 1=>follow w index none
 | k+2 =>
   let i := picked k
   (possible w.nextDomains i).all (fun s => follow w index (some (i,s)))
def localAccountPass (index:ℕ) : Bool :=
 let w:=account index
 checkAllGroups w && rowsOK w && omittedPrices w && routesOK index w
theorem allProofs (limit:ℕ)(certified:∀i,i < limit → localAccountPass i=true)
 (n:ℕ)(hn:n < limit) : chartSound (account n) := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have raw:=certified n hn
   simp only [localAccountPass,Bool.and_eq_true_iff] at raw
   obtain ⟨⟨⟨gp,rr⟩,kk⟩,rt⟩:=raw
   intro q fit
   by_contra bad
   have big:85400 < registered q:=lt_of_not_ge bad
   have next:=nextDomain (account n) gp rr kk q fit big
   have smaller (j:ℕ)(hj:j < n) : chartSound (account j):=ih j hj (lt_trans hj hn)
   cases ek:(account n).kind with
   | zero=>
     have empty:impossibleSeats (account n) none=true:=by simpa only [routesOK,ek] using rt
     exact impossibleMeansNoBoard _ none empty q next trivial
   | succ t=>
     cases t with
     | zero=>
       have go:follow (account n) n none=true:=by simpa only [routesOK,ek] using rt
       exact bad (followSound _ n none go smaller q next trivial)
     | succ k=>
       let i:=picked k
       have c:(possible (account n).nextDomains i).all
           (fun s=>follow (account n) n (some (i,s)))=true:=by
         simpa only [routesOK,ek,i] using rt
       have go:=List.all_eq_true.mp c (q i) (next i)
       exact bad (followSound _ n (some (i,q i)) go smaller q next rfl)

def physicallyAligned (f i s:Cell) : Bool := decide (
  (i=35 ↔ s=0) ∧ (i=17 ↔ s=35) ∧ (i=29 ↔ s=5) ∧ (i=23 ↔ s=30) ∧ (i=14 ↔ s=f))
def actualRoot (f:Cell)(w:Witness) : Bool :=
 (List.finRange 36).all (fun i=>(List.finRange 36).all (fun s=>
   !(physicallyAligned f i s) || decide (s ∈ possible w.inDomains i)))
theorem physicallyStarts (f:Cell)(w:Witness)(ok:actualRoot f w=true)
 (q:Equiv.Perm Cell)(h36:q 35=0)(h18:q 17=35)(h30:q 29=5)(h24:q 23=30)(h15:q 14=f) :
 Fits w q := by
 intro i
 have align (j s:Cell)(eq:q j=s) : i=j ↔ q i=s :=
   ⟨fun v=>by simpa only [v] using eq,fun v=>q.injective (v.trans eq.symm)⟩
 have al:physicallyAligned f i (q i)=true :=
   decide_eq_true ⟨align _ _ h36,align _ _ h18,align _ _ h30,align _ _ h24,align _ _ h15⟩
 have b:=List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_finRange _)) (q i) (List.mem_finRange _)
 rw [al] at b
 exact of_decide_eq_true b
/-- The four premises have different mathematical jobs: verify the divisor-square
invoices, tile bounds, omitted-seat limits, and coverage by real children. -/
def groupPremise (i:ℕ) := checkAllGroups (account i)
def tilePremise (i:ℕ) := rowsOK (account i)
def dropPremise (i:ℕ) := omittedPrices (account i)
def geoPremise (i:ℕ) := routesOK i (account i)
def sixAt (f:ℕ → Bool) (start:ℕ) : Bool := (List.range 6).all (fun n => f (start+n))
theorem fiveBills (f:ℕ → Bool) (a:sixAt f 0=true) (b:sixAt f 6=true) (c:sixAt f 12=true)
 (d:sixAt f 18=true) (e:sixAt f 24=true) (i:ℕ) (hi:i < 30) : f i=true := by
 have take (s:ℕ)(v:sixAt f s=true)(low:s ≤ i)(high:i < s+6) : f i=true := by
   have bound:i-s < 6:=by omega
   have o:=List.all_eq_true.mp v (i-s) (List.mem_range.mpr bound)
   have idd:s+(i-s)=i:=by omega
   simpa only [idd] using o
 by_cases h0:i < 6
 · exact take 0 a (by omega) (by omega)
 by_cases h1:i < 12
 · exact take 6 b (by omega) (by omega)
 by_cases h2:i < 18
 · exact take 12 c (by omega) (by omega)
 by_cases h3:i < 24
 · exact take 18 d (by omega) (by omega)
 exact take 24 e (by omega) (by omega)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem groupBill0 : sixAt groupPremise 0=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem groupBill6 : sixAt groupPremise 6=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem groupBill12 : sixAt groupPremise 12=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem groupBill18 : sixAt groupPremise 18=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem groupBill24 : sixAt groupPremise 24=true := by decide +kernel
theorem groupAll : ∀ n : ℕ, n < 30 → groupPremise n = true := fiveBills groupPremise groupBill0 groupBill6 groupBill12 groupBill18 groupBill24
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem tileBill : (List.range 30).all tilePremise=true := by decide +kernel
theorem tileAll (n:ℕ)(h:n < 30) : tilePremise n=true := List.all_eq_true.mp tileBill n (List.mem_range.mpr h)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem dropBill : (List.range 30).all dropPremise=true := by decide +kernel
theorem dropAll (n:ℕ)(h:n < 30) : dropPremise n=true := List.all_eq_true.mp dropBill n (List.mem_range.mpr h)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem geoBill : (List.range 30).all geoPremise=true := by decide +kernel
theorem geoAll (n:ℕ)(h:n < 30) : geoPremise n=true := List.all_eq_true.mp geoBill n (List.mem_range.mpr h)
theorem allLedgers (i:ℕ) (hi:i < 30) : localAccountPass i=true := by
 exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨groupAll i hi,tileAll i hi⟩,dropAll i hi⟩,geoAll i hi⟩
theorem inputA : actualRoot 24 (account 29)=true := by decide +kernel
theorem inputB : actualRoot 31 (account 28)=true := by decide +kernel
theorem completeSixOriginal : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1.H1 := by
 apply CompleteSixPhysicalLayouts.main
 · intro q p36 p18 p30 p24 p15
   have upper:=allProofs 30 allLedgers 29 (by decide) q (physicallyStarts 24 _ inputA q p36 p18 p30 p24 p15)
   change (∑ i : Cell,wt i * radial (q i)) - (∑ d ∈ Icc 1 18,cost q d) ≤ 85400
   exact (physicalEnergy q) ▸ upper
 · intro q p36 p18 p30 p24 p15
   have upper:=allProofs 30 allLedgers 28 (by decide) q (physicallyStarts 31 _ inputB q p36 p18 p30 p24 p15)
   change (∑ i : Cell,wt i * radial (q i)) - (∑ d ∈ Icc 1 18,cost q d) ≤ 85400
   exact (physicalEnergy q) ▸ upper
end SixPhysicalPriceReplay

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1.H1 :=
  SixPhysicalPriceReplay.completeSixOriginal
