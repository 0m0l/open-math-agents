import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1

/-! Four possible geometries for the three leading landmarks of the eight-square Delacorte puzzle.
At or above the target, tile 60 occupies a corner. Tile 30 is either opposite it
or one boundary step from the opposite corner; tile 48 occupies another corner.
Square symmetries leave one normalized configuration in the first case and three
in the second. Five finite tariff certificates pay the true divisor centroid fines.
Every price cancels because the placement is a permutation; every discounted physical-cell list is
checked directly. The score 137617 and the centered-moment pruning idea have prior
computational precedent in Pavlovsky's work. The upstream divisor identity is due
to @thehalvo; no claim of discovering the score is made. -/
open scoped BigOperators
open Finset
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-- The antipodal placement has just one normalized third corner. -/
def H1 : Prop := ∀q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 →
  let x (s:Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0) *
    ((x (q i))^2 + (y (q i))^2)) -
    (∑d ∈ Icc 1 32, (d.totient:ℤ)*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)) ≤ 550468

/-- The neighboring placement has three possible exact third corners. -/
def H2 : Prop := ∀q : Equiv.Perm (Fin 64), q 59=0 → q 29=55 → (q 47=7 ∨ q 47=56 ∨ q 47=63) →
  let x (s:Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0) *
    ((x (q i))^2 + (y (q i))^2)) -
    (∑d ∈ Icc 1 32, (d.totient:ℤ)*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)) ≤ 550468

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1.H3 := by
 intro first second g inj
 let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
 let radialWeight (i : (Fin 64)) : ℤ :=
  ∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0
 let X (s : (Fin 64)) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
 let Y (s : (Fin 64)) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
 let radial (q : Equiv.Perm (Fin 64)) (i : (Fin 64)) := (X (q i))^2 + (Y (q i))^2
 let centroid (q : Equiv.Perm (Fin 64)) (d : ℕ) :=
  (d.totient:ℤ)*((∑ i ∈ labels d,X (q i))^2+(∑ i ∈ labels d,Y (q i))^2)
 let funds (q : Equiv.Perm (Fin 64)) : ℤ := (∑ i,radialWeight i*radial q i)-
   ∑ d ∈ Icc 1 32,centroid q d
 let registered (g : (Fin 64) → (Fin 8 × Fin 8)) : ℤ :=
  let x := fun i => 2*((g i).1.val:ℤ)-((8:ℤ)-1)
  let y := fun i => 2*((g i).2.val:ℤ)-((8:ℤ)-1)
  ∑ d ∈ Icc 1 32,
    let s := univ.filter (fun i : (Fin 64) => d ∣ i.val+1)
    (d.totient:ℤ)*((s.card:ℤ)*(∑i∈s,((x i)^2+(y i)^2))-(∑i∈s,x i)^2-(∑i∈s,y i)^2)
 let flat (g : (Fin 64) → (Fin 8 × Fin 8)) (inj : Function.Injective g) : Equiv.Perm (Fin 64) :=
  (Equiv.ofBijective g ⟨inj,(Finite.injective_iff_surjective_of_equiv finProdFinEquiv.symm).mp inj⟩).trans finProdFinEquiv
 have xflat (g : (Fin 64) → (Fin 8 × Fin 8)) (inj : Function.Injective g) (i : (Fin 64)) :
  X (flat g inj i) = 2*((g i).1.val:ℤ)-((8:ℤ)-1) := by
  change 2*((((g i).2.val+8*(g i).1.val)/8:ℕ):ℤ)-7 = _
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 8),Nat.div_eq_of_lt (g i).2.isLt,Nat.zero_add]
  norm_num
 have yflat (g : (Fin 64) → (Fin 8 × Fin 8)) (inj : Function.Injective g) (i : (Fin 64)) :
  Y (flat g inj i) = 2*((g i).2.val:ℤ)-((8:ℤ)-1) := by
  change 2*((((g i).2.val+8*(g i).1.val)%8:ℕ):ℤ)-7 = _
  simp [Nat.add_mod,Nat.mod_eq_of_lt (g i).2.isLt]
 have dissection (q : Equiv.Perm (Fin 64)) :
  (∑ i,radialWeight i*radial q i) =
  ∑ d ∈ Icc 1 32,(d.totient:ℤ)*((labels d).card:ℤ)*(∑ i ∈ labels d,radial q i) := by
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
 have authentic (g : (Fin 64) → (Fin 8 × Fin 8)) (inj : Function.Injective g) :
  registered g = funds (flat g inj) := by
  let q := flat g inj
  change registered g = (∑ i,radialWeight i*radial q i) - ∑ d ∈ Icc 1 32,centroid q d
  rw [dissection,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only [registered,labels,centroid,radial]
  simp_rw [show ∀i,X (q i)=2*((g i).1.val:ℤ)-((8:ℤ)-1) from xflat g inj,
           show ∀i,Y (q i)=2*((g i).2.val:ℤ)-((8:ℤ)-1) from yflat g inj]
  ring
 let center (i : Fin 8) : ℤ := 2*(i.val:ℤ)-7
 let flip (b : Bool) : Fin 8 ≃ Fin 8 := if b then Fin.revPerm else Equiv.refl _
 let move (a b sw : Bool) : (Fin 8 × Fin 8) ≃ (Fin 8 × Fin 8) :=
  let h := (flip a).prodCongr (flip b)
  if sw then h.trans (Equiv.prodComm _ _) else h
 let line (d : ℕ) (u : (Fin 64) → ℤ) := ((labels d).card:ℤ)*(∑i∈labels d,(u i)^2)-
  (∑i∈labels d,u i)^2
 have lines (g : (Fin 64) → (Fin 8 × Fin 8)) : registered g =
  ∑d ∈ Icc 1 32,(d.totient:ℤ)*(line d (fun i=>center (g i).1)+line d (fun i=>center (g i).2)) := by
  apply Finset.sum_congr rfl
  intro d _
  simp only [line,labels,registered,center,show (8:ℤ)-1=7 by decide,Finset.sum_add_distrib]
  ring
 have minus (d : ℕ) (u : (Fin 64) → ℤ) : line d (fun i => -u i) = line d u := by
  simp [line,Finset.sum_neg_distrib]
 have rev (i : Fin 8) : center (flip true i)= -center i := by
  change 2*((8-(i.val+1):ℕ):ℤ)-7 = -(2*(i.val:ℤ)-7)
  have := i.isLt
  omega
 have refl (b : Bool) (d : ℕ) (u : (Fin 64) → Fin 8) :
  line d (fun i => center (flip b (u i))) = line d (fun i => center (u i)) := by
  cases b with
  | false => rfl
  | true => simpa only [rev] using minus d (fun i => center (u i))
 have same (a b sw : Bool) (g : (Fin 64) → (Fin 8 × Fin 8)) :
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
 let seat (p : (Fin 8 × Fin 8)) : (Fin 64) := finProdFinEquiv p
 let R (s:(Fin 64)) : ℤ := (X s)^2+(Y s)^2
 let W (i:Fin 64) : ℤ := (#[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]:Array ℤ)[i.val]?.getD 0
 let row (j:Fin 5) (i:Fin 64) : ℤ := ((#[#[128,448,548,976,608,1868,716,1936,1528,2336,644,4564,608,2636,3236,3536,608,5028,716,5376,3752,2236,568,7828,1664,2336,3136,5756,768,9500,872,5376,1800,1392,2236,8716,128,1596,1732,7680,128,8912,128,3868,5608,1288,128,10676,716,4448,1732,3984,128,7532,2036,8124,1936,1664,128,14932,128,1800,6348,5376],#[128,448,548,976,608,1868,716,1936,1528,2336,644,4564,608,2636,3236,3536,608,5028,716,5376,3752,2236,568,7828,1664,2336,3136,5756,768,9500,872,5376,1800,1392,2236,8716,128,1596,1732,7680,128,8912,128,3868,5608,1288,128,10676,716,4448,1732,3984,128,7532,2036,8124,1936,1664,128,16948,128,1800,6348,5376],#[128,448,548,976,608,1868,716,1936,1528,2336,644,4564,608,2636,3236,3536,608,5028,716,5376,3752,2236,568,7828,1664,2336,3136,5756,768,8508,872,5376,1800,1392,2236,8716,128,1596,1732,7680,128,8912,128,3868,5608,1288,128,10676,716,4448,1732,3984,128,7532,2036,8124,1936,1664,128,16948,128,1800,6348,5376],#[282,602,702,1132,766,2022,874,2100,1682,2500,802,4732,766,2800,3400,3700,766,5196,874,5544,3920,2400,722,8046,1818,2500,3300,5974,924,9708,1028,5544,1954,1548,2400,9116,282,1750,1886,7898,282,9312,282,4036,5826,1444,282,10414,874,4616,1886,4152,282,7750,2200,8342,2100,1818,282,17348,282,1954,6566,5544],#[344,664,764,1192,824,2084,932,2152,1744,2552,860,4787,824,2852,3452,3752,824,5251,932,5599,3975,2452,784,8084,1880,2552,3352,6012,984,9900,1088,5599,2016,1608,2452,9116,344,1812,1948,7936,344,9312,344,4091,5864,1504,344,10452,932,4671,1948,4207,344,7788,2252,8380,2152,1880,344,17348,344,2016,6604,5599]]:Array (Array ℤ))[j.val]?.getD #[])[i.val]?.getD 0
 let tariff (j:Fin 5) (i:Fin 64) : ℤ := ((#[#[17744,11264,7616,6064,6064,7616,11264,17744,11264,6064,3504,2352,2352,3504,6064,11264,7616,3504,1408,512,512,1408,3504,7616,6064,2352,512,0,0,512,2352,6064,6064,2352,512,0,0,512,2352,6064,7616,3504,1408,512,512,1408,3504,7616,11264,6064,3504,2352,2352,3504,6064,11264,17744,11264,7616,6064,6064,7616,11264,17744],#[17744,11264,7616,6064,6064,7616,11264,17744,11264,6064,3504,2352,2352,3504,6064,11264,7616,3504,1408,512,512,1408,3504,7616,6064,2352,512,0,0,512,2352,6064,6064,2352,512,0,0,512,2352,6064,7616,3504,1408,512,512,1408,3504,7616,11264,6064,3504,2352,2352,3504,6064,11264,17744,11264,7616,6064,6064,7616,11264,17744],#[17744,11264,7616,6064,6064,7616,11264,17744,11264,6064,3504,2352,2352,3504,6064,11264,7616,3504,1408,512,512,1408,3504,7616,6064,2352,512,0,0,512,2352,6064,6064,2352,512,0,0,512,2352,6064,7616,3504,1408,512,512,1408,3504,7616,11264,6064,3504,2352,2352,3504,6064,11264,17744,11264,7616,6064,6064,7616,11264,17744],#[17344,11049,7452,5912,5912,7452,11046,17344,11047,5900,3352,2199,2199,3352,5912,11103,7452,3352,1255,361,361,1255,3352,7449,5912,2198,361,-151,-151,359,2198,5912,5912,2199,359,-151,-152,358,2197,5910,7452,3352,1250,358,358,1253,3352,7448,11050,5910,3351,2196,2196,3350,5911,10864,17344,11107,7452,5909,5906,7448,11104,17344],#[17344,11009,7393,5849,5849,7393,11009,17344,11009,5849,3289,2137,2136,3289,5849,11008,7393,3289,1192,297,297,1193,3289,7393,5849,2136,297,-215,-215,296,2136,5849,5849,2136,296,-215,-215,296,2136,5848,7393,3289,1192,296,297,1192,3288,7393,11008,5849,3288,2136,2136,3288,5848,11008,17344,11008,7393,5848,5848,7393,11008,17344]]:Array (Array ℤ))[j.val]?.getD #[])[i.val]?.getD 0
 let gap (j:Fin 5) (i s:Fin 64) : ℤ := row j i + tariff j s - W i * R s
 let bank (j:Fin 5) : ℤ := (∑i:Fin 64,row j i)+(∑s:Fin 64,tariff j s)
 have weightTable : ∀ i:Fin 64,radialWeight i=W i := by
   dsimp only [radialWeight,labels,W]
   decide +kernel
 have balance (q:Equiv.Perm (Fin 64)) (j:Fin 5) :
  (∑i:Fin 64,gap j i (q i))=bank j-∑i:Fin 64,radialWeight i*radial q i := by
  have site:(∑i:Fin 64,tariff j (q i))=∑s:Fin 64,tariff j s := Equiv.sum_comp q (tariff j)
  simp only [gap,bank,radial,R,weightTable,Finset.sum_sub_distrib,Finset.sum_add_distrib,site]
 have fineNonneg (q:Equiv.Perm (Fin 64)) (d:ℕ) : 0 ≤ centroid q d := by
  dsimp only [centroid]
  positivity
 have tripleUnits (a b c:Fin 64):2 ≤ (X a+(X b+X c))^2+(Y a+(Y b+Y c))^2 := by
  have unitSquare (v:ℤ)(nv:v ≠ 0):1 ≤ v^2 := by
   have h:0 < v^2 := by simpa only [pow_two] using (mul_self_pos.2 nv)
   omega
  have ax:X a+(X b+X c) ≠ 0 := by
   dsimp only [X]
   omega
  have ay:Y a+(Y b+Y c) ≠ 0 := by
   dsimp only [Y]
   omega
  linarith only [unitSquare _ ax,unitSquare _ ay]
 have stage0 (q:Equiv.Perm (Fin 64)) (bad : R (q 59) ≠ 98) : funds q ≤ 550224 := by
  let permit (i s:Fin 64) : Prop := (i=59 → R s ≠ 98) ∧ True
  have guard (i:Fin 64) : (i=59 → R (q i) ≠ 98) := by
   rintro rfl
   exact bad
  have permitted (i:Fin 64) : permit i (q i) := ⟨guard i,True.intro⟩
  have allowed : ∀i s:Fin 64, permit i s → 0 ≤ gap 0 i s := by
   dsimp only [permit,gap,row,tariff,W,R,X,Y]
   decide +kernel
  have nn (i:Fin 64) : 0 ≤ gap 0 i (q i) := allowed i _ (permitted i)
  have money:bank 0=550224 := by
   dsimp only [bank,row,tariff]
   decide +kernel
  have bal:=balance q 0
  rw [money] at bal
  have paid:0 ≤ ∑i:Fin 64,gap 0 i (q i) := Finset.sum_nonneg (fun i _=>nn i)
  have deductions:0 ≤ ∑d ∈ Icc 1 32,centroid q d := Finset.sum_nonneg (fun d _=>fineNonneg q d)
  change (∑i:Fin 64,radialWeight i*radial q i)-∑d∈Icc 1 32,centroid q d ≤ _
  omega
 have stage1 (q:Equiv.Perm (Fin 64)) (h60 : q 59=0) (bad : q 29 ∉ ({47,55,61,62,63}:Finset (Fin 64))) : funds q ≤ 550464 := by
  let permit (i s:Fin 64) : Prop := (i=59 ↔ s=0) ∧ (i=29 → s ∉ ({47,55,61,62,63}:Finset (Fin 64))) ∧ True
  have at60 (i:Fin 64) : (i=59 ↔ q i=0) := ⟨fun h=>(congrArg q h).trans h60,fun h=>q.injective (h.trans h60.symm)⟩
  have guard (i:Fin 64) : (i=29 → (q i) ∉ ({47,55,61,62,63}:Finset (Fin 64))) := by
   rintro rfl
   exact bad
  have permitted (i:Fin 64) : permit i (q i) := ⟨at60 i,guard i,True.intro⟩
  have allowed : ∀i s:Fin 64, permit i s → 0 ≤ gap 1 i s := by
   dsimp only [permit,gap,row,tariff,W,R,X,Y]
   decide +kernel
  have nn (i:Fin 64) : 0 ≤ gap 1 i (q i) := allowed i _ (permitted i)
  have money:bank 1=552240 := by
   dsimp only [bank,row,tariff]
   decide +kernel
  have bal:=balance q 1
  rw [money] at bal
  have invoice23: 88 ≤ (gap 1 22 (q 22) + (gap 1 45 (q 45)))+centroid q 23 := by
   by_cases expensivea: 88 ≤ gap 1 22 (q 22)
   · have nonnegFine:=fineNonneg q 23
     have nonnegb:=nn 45
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,4,0,0,5,0,0,0,0,6,0,0,7,0,0,0,0,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(32,-3,-3),(0,-3,-1),(0,-3,1),(32,-3,3),(0,-1,-3),(0,-1,3),(0,1,-3),(0,1,3),(32,3,-3),(0,3,-1),(0,3,1),(32,3,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 22 s → gap 1 22 s < 88 → reada (ixa s)=(gap 1 22 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 22) (permitted 22) (lt_of_not_ge expensivea)
   by_cases expensiveb: 88 ≤ gap 1 45 (q 45)
   · have nonnegFine:=fineNonneg q 23
     have nonnega:=nn 22
     omega
   let ixb (s:Fin 64) : Fin 16 := (#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0]:Array (Fin 16))[s.val]?.getD 0
   let readb (c:Fin 16) : ℤ × ℤ × ℤ := (#[(32,-5,-3),(0,-5,-1),(0,-5,1),(32,-5,3),(32,-3,-5),(32,-3,5),(0,-1,-5),(0,-1,5),(0,1,-5),(0,1,5),(32,3,-5),(32,3,5),(32,5,-3),(0,5,-1),(0,5,1),(32,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 45 s → gap 1 45 s < 88 → readb (ixb s)=(gap 1 45 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 45) (permitted 45) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 16), 88 ≤ ((reada a).1 + ((readb b).1))+22*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 22)) (ixb (q 45))
   rw [repa,repb] at observed
   have members:labels 23=({22,45}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 23=22 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (22:(Fin 64)) ∉ ({45} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice24: 32 ≤ (gap 1 23 (q 23) + (gap 1 47 (q 47)))+centroid q 24 := by
   by_cases expensivea: 32 ≤ gap 1 23 (q 23)
   · have nonnegFine:=fineNonneg q 24
     have nonnegb:=nn 47
     omega
   let ixa (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,6,0,0,0,0,7,0]:Array (Fin 8))[s.val]?.getD 0
   let reada (c:Fin 8) : ℤ × ℤ × ℤ := (#[(0,-7,-5),(0,-7,5),(0,-5,-7),(0,-5,7),(0,5,-7),(0,5,7),(0,7,-5),(0,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 23 s → gap 1 23 s < 32 → reada (ixa s)=(gap 1 23 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 23) (permitted 23) (lt_of_not_ge expensivea)
   by_cases expensiveb: 32 ≤ gap 1 47 (q 47)
   · have nonnegFine:=fineNonneg q 24
     have nonnega:=nn 23
     omega
   let ixb (s:Fin 64) : Fin 3 := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2]:Array (Fin 3))[s.val]?.getD 0
   let readb (c:Fin 3) : ℤ × ℤ × ℤ := (#[(0,-7,7),(0,7,-7),(0,7,7)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 47 s → gap 1 47 s < 32 → readb (ixb s)=(gap 1 47 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 47) (permitted 47) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 8)(b:Fin 3), 32 ≤ ((reada a).1 + ((readb b).1))+8*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 23)) (ixb (q 47))
   rw [repa,repb] at observed
   have members:labels 24=({23,47}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 24=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (23:(Fin 64)) ∉ ({47} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice25: 80 ≤ (gap 1 24 (q 24) + (gap 1 49 (q 49)))+centroid q 25 := by
   by_cases expensivea: 80 ≤ gap 1 24 (q 24)
   · have nonnegFine:=fineNonneg q 25
     have nonnegb:=nn 49
     omega
   let ixa (s:Fin 64) : Fin 16 := (#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0]:Array (Fin 16))[s.val]?.getD 0
   let reada (c:Fin 16) : ℤ × ℤ × ℤ := (#[(0,-5,-3),(64,-5,-1),(64,-5,1),(0,-5,3),(0,-3,-5),(0,-3,5),(64,-1,-5),(64,-1,5),(64,1,-5),(64,1,5),(0,3,-5),(0,3,5),(0,5,-3),(64,5,-1),(64,5,1),(0,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 24 s → gap 1 24 s < 80 → reada (ixa s)=(gap 1 24 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 24) (permitted 24) (lt_of_not_ge expensivea)
   by_cases expensiveb: 80 ≤ gap 1 49 (q 49)
   · have nonnegFine:=fineNonneg q 25
     have nonnega:=nn 24
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,6,0,0,7,0,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(0,-7,-3),(0,-7,3),(0,-3,-7),(0,-3,7),(0,3,-7),(0,3,7),(0,7,-3),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 49 s → gap 1 49 s < 80 → readb (ixb s)=(gap 1 49 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 49) (permitted 49) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 16)(b:Fin 8), 80 ≤ ((reada a).1 + ((readb b).1))+20*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 24)) (ixb (q 49))
   rw [repa,repb] at observed
   have members:labels 25=({24,49}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 25=20 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (24:(Fin 64)) ∉ ({49} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice27: 72 ≤ (gap 1 26 (q 26) + (gap 1 53 (q 53)))+centroid q 27 := by
   by_cases expensivea: 72 ≤ gap 1 26 (q 26)
   · have nonnegFine:=fineNonneg q 27
     have nonnegb:=nn 53
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,1,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,8,0,0,0,0,9,0,0,0,0,10,11,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(0,-7,-1),(0,-7,1),(0,-5,-5),(0,-5,5),(0,-1,-7),(0,-1,7),(0,1,-7),(0,1,7),(0,5,-5),(0,5,5),(0,7,-1),(0,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 26 s → gap 1 26 s < 72 → reada (ixa s)=(gap 1 26 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 26) (permitted 26) (lt_of_not_ge expensivea)
   by_cases expensiveb: 72 ≤ gap 1 53 (q 53)
   · have nonnegFine:=fineNonneg q 27
     have nonnega:=nn 26
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,6,0,0,0,0,7,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(0,-7,-5),(0,-7,5),(0,-5,-7),(0,-5,7),(0,5,-7),(0,5,7),(0,7,-5),(0,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 53 s → gap 1 53 s < 72 → readb (ixb s)=(gap 1 53 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 53) (permitted 53) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 8), 72 ≤ ((reada a).1 + ((readb b).1))+18*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 26)) (ixb (q 53))
   rw [repa,repb] at observed
   have members:labels 27=({26,53}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 27=18 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (26:(Fin 64)) ∉ ({53} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice29: 64 ≤ (gap 1 28 (q 28) + (gap 1 57 (q 57)))+centroid q 29 := by
   by_cases expensivea: 64 ≤ gap 1 28 (q 28)
   · have nonnegFine:=fineNonneg q 29
     have nonnegb:=nn 57
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,0,8,0,0,9,0,0,0,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(0,-5,-1),(0,-5,1),(16,-3,-3),(16,-3,3),(0,-1,-5),(0,-1,5),(0,1,-5),(0,1,5),(16,3,-3),(16,3,3),(0,5,-1),(0,5,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 28 s → gap 1 28 s < 64 → reada (ixa s)=(gap 1 28 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 28) (permitted 28) (lt_of_not_ge expensivea)
   by_cases expensiveb: 64 ≤ gap 1 57 (q 57)
   · have nonnegFine:=fineNonneg q 29
     have nonnega:=nn 28
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,5,0,0,0,6,0,0,7,0,0,0,0,0,0,0,0,0,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(0,-5,-3),(0,-5,3),(0,-3,-5),(0,-3,5),(0,3,-5),(0,3,5),(0,5,-3),(0,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 57 s → gap 1 57 s < 64 → readb (ixb s)=(gap 1 57 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 57) (permitted 57) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 8), 64 ≤ ((reada a).1 + ((readb b).1))+28*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 28)) (ixb (q 57))
   rw [repa,repb] at observed
   have members:labels 29=({28,57}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 29=28 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (28:(Fin 64)) ∉ ({57} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice30: 1344 ≤ (gap 1 29 (q 29))+centroid q 30 := by
   by_cases expensivea: 1344 ≤ gap 1 29 (q 29)
   · have nonnegFine:=fineNonneg q 30
     omega
   let ixa (s:Fin 64) : Fin 14 := (#[0,0,1,0,0,2,3,4,5,0,0,0,0,0,0,6,7,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,11,12,13,0,0,0,0,0]:Array (Fin 14))[s.val]?.getD 0
   let reada (c:Fin 14) : ℤ × ℤ × ℤ := (#[(192,-7,-5),(992,-7,-3),(992,-7,3),(192,-7,5),(0,-7,7),(192,-5,-7),(192,-5,7),(992,-3,-7),(992,-3,7),(992,3,-7),(192,5,-7),(0,7,-7),(192,7,-5),(992,7,-3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 29 s → gap 1 29 s < 1344 → reada (ixa s)=(gap 1 29 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 29) (permitted 29) (lt_of_not_ge expensivea)
   have core: ∀(a:Fin 14), 1344 ≤ ((reada a).1)+8*(((reada a).2.1 + (X 0))^2+((reada a).2.2 + (Y 0))^2) := by
    dsimp only [reada,X,Y]
    decide +kernel
   have observed:=core (ixa (q 29))
   rw [repa] at observed
   have members:labels 30=({29,59}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 30=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (29:(Fin 64)) ∉ ({59} : Finset (Fin 64))), Finset.sum_singleton,h60] using observed
  have invoice31: 96 ≤ (gap 1 30 (q 30) + (gap 1 61 (q 61)))+centroid q 31 := by
   by_cases expensivea: 96 ≤ gap 1 30 (q 30)
   · have nonnegFine:=fineNonneg q 31
     have nonnegb:=nn 61
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,0,8,0,0,9,0,0,0,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(0,-5,-1),(0,-5,1),(48,-3,-3),(48,-3,3),(0,-1,-5),(0,-1,5),(0,1,-5),(0,1,5),(48,3,-3),(48,3,3),(0,5,-1),(0,5,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 30 s → gap 1 30 s < 96 → reada (ixa s)=(gap 1 30 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 30) (permitted 30) (lt_of_not_ge expensivea)
   by_cases expensiveb: 96 ≤ gap 1 61 (q 61)
   · have nonnegFine:=fineNonneg q 31
     have nonnega:=nn 30
     omega
   let ixb (s:Fin 64) : Fin 20 := (#[0,0,0,0,1,0,0,0,0,2,3,0,0,4,5,0,0,6,0,0,0,0,7,0,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,0,12,0,0,0,0,13,0,0,14,15,0,0,16,17,0,0,0,0,18,19,0,0,0]:Array (Fin 20))[s.val]?.getD 0
   let readb (c:Fin 20) : ℤ × ℤ × ℤ := (#[(64,-7,-1),(64,-7,1),(64,-5,-5),(0,-5,-3),(0,-5,3),(64,-5,5),(0,-3,-5),(0,-3,5),(64,-1,-7),(64,-1,7),(64,1,-7),(64,1,7),(0,3,-5),(0,3,5),(64,5,-5),(0,5,-3),(0,5,3),(64,5,5),(64,7,-1),(64,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 61 s → gap 1 61 s < 96 → readb (ixb s)=(gap 1 61 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 61) (permitted 61) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 20), 96 ≤ ((reada a).1 + ((readb b).1))+30*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 30)) (ixb (q 61))
   rw [repa,repb] at observed
   have members:labels 31=({30,61}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 31=30 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (30:(Fin 64)) ∉ ({61} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have unpack_rows (f:(Fin 64) → ℤ) : (∑i ∈ ({22,23,24,26,28,29,30,45,47,49,53,57,61}:Finset (Fin 64)),f i)=f 22 + (f 23 + (f 24 + (f 26 + (f 28 + (f 29 + (f 30 + (f 45 + (f 47 + (f 49 + (f 53 + (f 57 + (f 61)))))))))))) := by
   simp only [Finset.sum_insert (by decide : (22:(Fin 64)) ∉ ({23,24,26,28,29,30,45,47,49,53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (23:(Fin 64)) ∉ ({24,26,28,29,30,45,47,49,53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (24:(Fin 64)) ∉ ({26,28,29,30,45,47,49,53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (26:(Fin 64)) ∉ ({28,29,30,45,47,49,53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (28:(Fin 64)) ∉ ({29,30,45,47,49,53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (29:(Fin 64)) ∉ ({30,45,47,49,53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (30:(Fin 64)) ∉ ({45,47,49,53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (45:(Fin 64)) ∉ ({47,49,53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (47:(Fin 64)) ∉ ({49,53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (49:(Fin 64)) ∉ ({53,57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (53:(Fin 64)) ∉ ({57,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (57:(Fin 64)) ∉ ({61} : Finset (Fin 64))), Finset.sum_singleton]
  have unpack_fines (f:ℕ → ℤ) : (∑i ∈ ({23,24,25,27,29,30,31}:Finset ℕ),f i)=f 23 + (f 24 + (f 25 + (f 27 + (f 29 + (f 30 + (f 31)))))) := by
   simp only [Finset.sum_insert (by decide : (23:ℕ) ∉ ({24,25,27,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (24:ℕ) ∉ ({25,27,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (25:ℕ) ∉ ({27,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (27:ℕ) ∉ ({29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (29:ℕ) ∉ ({30,31} : Finset ℕ)), Finset.sum_insert (by decide : (30:ℕ) ∉ ({31} : Finset ℕ)), Finset.sum_singleton]
  have paid:=Finset.sum_le_univ_sum_of_nonneg (s:=({22,23,24,26,28,29,30,45,47,49,53,57,61}:Finset (Fin 64))) nn
  rw [unpack_rows] at paid
  have deductions:=Finset.sum_le_sum_of_subset_of_nonneg (f:=centroid q)
   (show ({23,24,25,27,29,30,31}:Finset ℕ) ⊆ Icc 1 32 by decide) (fun d _ _=>fineNonneg q d)
  rw [unpack_fines] at deductions
  change (∑i:Fin 64,radialWeight i*radial q i)-∑d∈Icc 1 32,centroid q d ≤ _
  omega
 have stage2 (q:Equiv.Perm (Fin 64)) (h60 : q 59=0) (h30 : q 29=47) : funds q ≤ 550464 := by
  let permit (i s:Fin 64) : Prop := (i=59 ↔ s=0) ∧ (i=29 ↔ s=47) ∧ True
  have at60 (i:Fin 64) : (i=59 ↔ q i=0) := ⟨fun h=>(congrArg q h).trans h60,fun h=>q.injective (h.trans h60.symm)⟩
  have at30 (i:Fin 64) : (i=29 ↔ q i=47) := ⟨fun h=>(congrArg q h).trans h30,fun h=>q.injective (h.trans h30.symm)⟩
  have permitted (i:Fin 64) : permit i (q i) := ⟨at60 i,at30 i,True.intro⟩
  have allowed : ∀i s:Fin 64, permit i s → 0 ≤ gap 2 i s := by
   dsimp only [permit,gap,row,tariff,W,R,X,Y]
   decide +kernel
  have nn (i:Fin 64) : 0 ≤ gap 2 i (q i) := allowed i _ (permitted i)
  have money:bank 2=551248 := by
   dsimp only [bank,row,tariff]
   decide +kernel
  have bal:=balance q 2
  rw [money] at bal
  have invoice20: 272 ≤ (gap 2 19 (q 19) + (gap 2 39 (q 39)))+centroid q 20 := by
   by_cases expensivea: 272 ≤ gap 2 19 (q 19)
   · have nonnegFine:=fineNonneg q 20
     have nonnegb:=nn 39
     omega
   let ixa (s:Fin 64) : Fin 27 := (#[0,0,1,2,3,4,5,0,6,7,0,0,0,0,8,9,10,0,0,0,0,0,0,11,12,0,0,0,0,0,0,13,14,0,0,0,0,0,0,15,16,0,0,0,0,0,0,0,17,18,0,0,0,0,19,20,0,21,22,23,24,25,26,0]:Array (Fin 27))[s.val]?.getD 0
   let reada (c:Fin 27) : ℤ × ℤ × ℤ := (#[(64,-7,-5),(0,-7,-3),(240,-7,-1),(240,-7,1),(0,-7,3),(64,-7,5),(64,-5,-7),(240,-5,-5),(240,-5,5),(64,-5,7),(0,-3,-7),(0,-3,7),(240,-1,-7),(240,-1,7),(240,1,-7),(240,1,7),(0,3,-7),(64,5,-7),(240,5,-5),(240,5,5),(64,5,7),(64,7,-5),(0,7,-3),(240,7,-1),(240,7,1),(0,7,3),(64,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 19 s → gap 2 19 s < 272 → reada (ixa s)=(gap 2 19 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 19) (permitted 19) (lt_of_not_ge expensivea)
   by_cases expensiveb: 272 ≤ gap 2 39 (q 39)
   · have nonnegFine:=fineNonneg q 20
     have nonnega:=nn 19
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,6,0,0,0,0,7,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(0,-7,-5),(0,-7,5),(0,-5,-7),(0,-5,7),(0,5,-7),(0,5,7),(0,7,-5),(0,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 39 s → gap 2 39 s < 272 → readb (ixb s)=(gap 2 39 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 39) (permitted 39) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 27)(b:Fin 8), 272 ≤ ((reada a).1 + ((readb b).1))+8*(((reada a).2.1 + ((readb b).2.1 + (X 0)))^2+((reada a).2.2 + ((readb b).2.2 + (Y 0)))^2) := by
    dsimp only [reada,readb,X,Y]
    decide +kernel
   have observed:=core (ixa (q 19)) (ixb (q 39))
   rw [repa,repb] at observed
   have members:labels 20=({19,39,59}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 20=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (19:(Fin 64)) ∉ ({39,59} : Finset (Fin 64))), Finset.sum_insert (by decide : (39:(Fin 64)) ∉ ({59} : Finset (Fin 64))), Finset.sum_singleton,h60] using observed
  have invoice23: 88 ≤ (gap 2 22 (q 22) + (gap 2 45 (q 45)))+centroid q 23 := by
   by_cases expensivea: 88 ≤ gap 2 22 (q 22)
   · have nonnegFine:=fineNonneg q 23
     have nonnegb:=nn 45
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,4,0,0,5,0,0,0,0,6,0,0,7,0,0,0,0,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(32,-3,-3),(0,-3,-1),(0,-3,1),(32,-3,3),(0,-1,-3),(0,-1,3),(0,1,-3),(0,1,3),(32,3,-3),(0,3,-1),(0,3,1),(32,3,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 22 s → gap 2 22 s < 88 → reada (ixa s)=(gap 2 22 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 22) (permitted 22) (lt_of_not_ge expensivea)
   by_cases expensiveb: 88 ≤ gap 2 45 (q 45)
   · have nonnegFine:=fineNonneg q 23
     have nonnega:=nn 22
     omega
   let ixb (s:Fin 64) : Fin 16 := (#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0]:Array (Fin 16))[s.val]?.getD 0
   let readb (c:Fin 16) : ℤ × ℤ × ℤ := (#[(32,-5,-3),(0,-5,-1),(0,-5,1),(32,-5,3),(32,-3,-5),(32,-3,5),(0,-1,-5),(0,-1,5),(0,1,-5),(0,1,5),(32,3,-5),(32,3,5),(32,5,-3),(0,5,-1),(0,5,1),(32,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 45 s → gap 2 45 s < 88 → readb (ixb s)=(gap 2 45 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 45) (permitted 45) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 16), 88 ≤ ((reada a).1 + ((readb b).1))+22*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 22)) (ixb (q 45))
   rw [repa,repb] at observed
   have members:labels 23=({22,45}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 23=22 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (22:(Fin 64)) ∉ ({45} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice25: 80 ≤ (gap 2 24 (q 24) + (gap 2 49 (q 49)))+centroid q 25 := by
   by_cases expensivea: 80 ≤ gap 2 24 (q 24)
   · have nonnegFine:=fineNonneg q 25
     have nonnegb:=nn 49
     omega
   let ixa (s:Fin 64) : Fin 16 := (#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0]:Array (Fin 16))[s.val]?.getD 0
   let reada (c:Fin 16) : ℤ × ℤ × ℤ := (#[(0,-5,-3),(64,-5,-1),(64,-5,1),(0,-5,3),(0,-3,-5),(0,-3,5),(64,-1,-5),(64,-1,5),(64,1,-5),(64,1,5),(0,3,-5),(0,3,5),(0,5,-3),(64,5,-1),(64,5,1),(0,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 24 s → gap 2 24 s < 80 → reada (ixa s)=(gap 2 24 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 24) (permitted 24) (lt_of_not_ge expensivea)
   by_cases expensiveb: 80 ≤ gap 2 49 (q 49)
   · have nonnegFine:=fineNonneg q 25
     have nonnega:=nn 24
     omega
   let ixb (s:Fin 64) : Fin 7 := (#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,6,0,0]:Array (Fin 7))[s.val]?.getD 0
   let readb (c:Fin 7) : ℤ × ℤ × ℤ := (#[(0,-7,-3),(0,-7,3),(0,-3,-7),(0,-3,7),(0,3,-7),(0,7,-3),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 49 s → gap 2 49 s < 80 → readb (ixb s)=(gap 2 49 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 49) (permitted 49) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 16)(b:Fin 7), 80 ≤ ((reada a).1 + ((readb b).1))+20*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 24)) (ixb (q 49))
   rw [repa,repb] at observed
   have members:labels 25=({24,49}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 25=20 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (24:(Fin 64)) ∉ ({49} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice26: 48 ≤ (gap 2 25 (q 25) + (gap 2 51 (q 51)))+centroid q 26 := by
   by_cases expensivea: 48 ≤ gap 2 25 (q 25)
   · have nonnegFine:=fineNonneg q 26
     have nonnegb:=nn 51
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,1,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,8,0,0,0,0,9,0,0,0,0,10,11,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(0,-7,-1),(0,-7,1),(0,-5,-5),(0,-5,5),(0,-1,-7),(0,-1,7),(0,1,-7),(0,1,7),(0,5,-5),(0,5,5),(0,7,-1),(0,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 25 s → gap 2 25 s < 48 → reada (ixa s)=(gap 2 25 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 25) (permitted 25) (lt_of_not_ge expensivea)
   by_cases expensiveb: 48 ≤ gap 2 51 (q 51)
   · have nonnegFine:=fineNonneg q 26
     have nonnega:=nn 25
     omega
   let ixb (s:Fin 64) : Fin 7 := (#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,6,0,0]:Array (Fin 7))[s.val]?.getD 0
   let readb (c:Fin 7) : ℤ × ℤ × ℤ := (#[(0,-7,-3),(0,-7,3),(0,-3,-7),(0,-3,7),(0,3,-7),(0,7,-3),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 51 s → gap 2 51 s < 48 → readb (ixb s)=(gap 2 51 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 51) (permitted 51) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 7), 48 ≤ ((reada a).1 + ((readb b).1))+12*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 25)) (ixb (q 51))
   rw [repa,repb] at observed
   have members:labels 26=({25,51}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 26=12 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (25:(Fin 64)) ∉ ({51} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice27: 72 ≤ (gap 2 26 (q 26) + (gap 2 53 (q 53)))+centroid q 27 := by
   by_cases expensivea: 72 ≤ gap 2 26 (q 26)
   · have nonnegFine:=fineNonneg q 27
     have nonnegb:=nn 53
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,1,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,8,0,0,0,0,9,0,0,0,0,10,11,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(0,-7,-1),(0,-7,1),(0,-5,-5),(0,-5,5),(0,-1,-7),(0,-1,7),(0,1,-7),(0,1,7),(0,5,-5),(0,5,5),(0,7,-1),(0,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 26 s → gap 2 26 s < 72 → reada (ixa s)=(gap 2 26 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 26) (permitted 26) (lt_of_not_ge expensivea)
   by_cases expensiveb: 72 ≤ gap 2 53 (q 53)
   · have nonnegFine:=fineNonneg q 27
     have nonnega:=nn 26
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,6,0,0,0,0,7,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(0,-7,-5),(0,-7,5),(0,-5,-7),(0,-5,7),(0,5,-7),(0,5,7),(0,7,-5),(0,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 53 s → gap 2 53 s < 72 → readb (ixb s)=(gap 2 53 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 53) (permitted 53) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 8), 72 ≤ ((reada a).1 + ((readb b).1))+18*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 26)) (ixb (q 53))
   rw [repa,repb] at observed
   have members:labels 27=({26,53}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 27=18 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (26:(Fin 64)) ∉ ({53} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice30: 128 ≤ centroid q 30 := by
   have core: 128 ≤ 8*((X 47 + (X 0))^2+(Y 47 + (Y 0))^2) := by
    dsimp only [X,Y]
    decide +kernel
   have observed:=core
   have members:labels 30=({29,59}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 30=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (29:(Fin 64)) ∉ ({59} : Finset (Fin 64))), Finset.sum_singleton,h30,h60] using observed
  have invoice31: 96 ≤ (gap 2 30 (q 30) + (gap 2 61 (q 61)))+centroid q 31 := by
   by_cases expensivea: 96 ≤ gap 2 30 (q 30)
   · have nonnegFine:=fineNonneg q 31
     have nonnegb:=nn 61
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,0,8,0,0,9,0,0,0,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(0,-5,-1),(0,-5,1),(48,-3,-3),(48,-3,3),(0,-1,-5),(0,-1,5),(0,1,-5),(0,1,5),(48,3,-3),(48,3,3),(0,5,-1),(0,5,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 30 s → gap 2 30 s < 96 → reada (ixa s)=(gap 2 30 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 30) (permitted 30) (lt_of_not_ge expensivea)
   by_cases expensiveb: 96 ≤ gap 2 61 (q 61)
   · have nonnegFine:=fineNonneg q 31
     have nonnega:=nn 30
     omega
   let ixb (s:Fin 64) : Fin 20 := (#[0,0,0,0,1,0,0,0,0,2,3,0,0,4,5,0,0,6,0,0,0,0,7,0,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,0,12,0,0,0,0,13,0,0,14,15,0,0,16,17,0,0,0,0,18,19,0,0,0]:Array (Fin 20))[s.val]?.getD 0
   let readb (c:Fin 20) : ℤ × ℤ × ℤ := (#[(64,-7,-1),(64,-7,1),(64,-5,-5),(0,-5,-3),(0,-5,3),(64,-5,5),(0,-3,-5),(0,-3,5),(64,-1,-7),(64,-1,7),(64,1,-7),(64,1,7),(0,3,-5),(0,3,5),(64,5,-5),(0,5,-3),(0,5,3),(64,5,5),(64,7,-1),(64,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 61 s → gap 2 61 s < 96 → readb (ixb s)=(gap 2 61 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 61) (permitted 61) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 20), 96 ≤ ((reada a).1 + ((readb b).1))+30*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 30)) (ixb (q 61))
   rw [repa,repb] at observed
   have members:labels 31=({30,61}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 31=30 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (30:(Fin 64)) ∉ ({61} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have unpack_rows (f:(Fin 64) → ℤ) : (∑i ∈ ({19,22,24,25,26,30,39,45,49,51,53,61}:Finset (Fin 64)),f i)=f 19 + (f 22 + (f 24 + (f 25 + (f 26 + (f 30 + (f 39 + (f 45 + (f 49 + (f 51 + (f 53 + (f 61))))))))))) := by
   simp only [Finset.sum_insert (by decide : (19:(Fin 64)) ∉ ({22,24,25,26,30,39,45,49,51,53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (22:(Fin 64)) ∉ ({24,25,26,30,39,45,49,51,53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (24:(Fin 64)) ∉ ({25,26,30,39,45,49,51,53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (25:(Fin 64)) ∉ ({26,30,39,45,49,51,53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (26:(Fin 64)) ∉ ({30,39,45,49,51,53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (30:(Fin 64)) ∉ ({39,45,49,51,53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (39:(Fin 64)) ∉ ({45,49,51,53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (45:(Fin 64)) ∉ ({49,51,53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (49:(Fin 64)) ∉ ({51,53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (51:(Fin 64)) ∉ ({53,61} : Finset (Fin 64))), Finset.sum_insert (by decide : (53:(Fin 64)) ∉ ({61} : Finset (Fin 64))), Finset.sum_singleton]
  have unpack_fines (f:ℕ → ℤ) : (∑i ∈ ({20,23,25,26,27,30,31}:Finset ℕ),f i)=f 20 + (f 23 + (f 25 + (f 26 + (f 27 + (f 30 + (f 31)))))) := by
   simp only [Finset.sum_insert (by decide : (20:ℕ) ∉ ({23,25,26,27,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (23:ℕ) ∉ ({25,26,27,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (25:ℕ) ∉ ({26,27,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (26:ℕ) ∉ ({27,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (27:ℕ) ∉ ({30,31} : Finset ℕ)), Finset.sum_insert (by decide : (30:ℕ) ∉ ({31} : Finset ℕ)), Finset.sum_singleton]
  have paid:=Finset.sum_le_univ_sum_of_nonneg (s:=({19,22,24,25,26,30,39,45,49,51,53,61}:Finset (Fin 64))) nn
  rw [unpack_rows] at paid
  have deductions:=Finset.sum_le_sum_of_subset_of_nonneg (f:=centroid q)
   (show ({20,23,25,26,27,30,31}:Finset ℕ) ⊆ Icc 1 32 by decide) (fun d _ _=>fineNonneg q d)
  rw [unpack_fines] at deductions
  change (∑i:Fin 64,radialWeight i*radial q i)-∑d∈Icc 1 32,centroid q d ≤ _
  omega
 have stage3 (q:Equiv.Perm (Fin 64)) (h60 : q 59=0) (h30 : q 29=55) (bad : R (q 47) ≠ 98) : funds q ≤ 550440 := by
  let permit (i s:Fin 64) : Prop := (i=59 ↔ s=0) ∧ (i=29 ↔ s=55) ∧ (i=47 → R s ≠ 98) ∧ True
  have at60 (i:Fin 64) : (i=59 ↔ q i=0) := ⟨fun h=>(congrArg q h).trans h60,fun h=>q.injective (h.trans h60.symm)⟩
  have at30 (i:Fin 64) : (i=29 ↔ q i=55) := ⟨fun h=>(congrArg q h).trans h30,fun h=>q.injective (h.trans h30.symm)⟩
  have guard (i:Fin 64) : (i=47 → R (q i) ≠ 98) := by
   rintro rfl
   exact bad
  have permitted (i:Fin 64) : permit i (q i) := ⟨at60 i,at30 i,guard i,True.intro⟩
  have allowed : ∀i s:Fin 64, permit i s → 0 ≤ gap 3 i s := by
   dsimp only [permit,gap,row,tariff,W,R,X,Y]
   decide +kernel
  have nn (i:Fin 64) : 0 ≤ gap 3 i (q i) := allowed i _ (permitted i)
  have money:bank 3=551781 := by
   dsimp only [bank,row,tariff]
   decide +kernel
  have bal:=balance q 3
  rw [money] at bal
  have invoice15: 48 ≤ (gap 3 14 (q 14) + (gap 3 44 (q 44)))+centroid q 15 := by
   by_cases expensivea: 48 ≤ gap 3 14 (q 14)
   · have nonnegFine:=fineNonneg q 15
     have nonnegb:=nn 44
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,1,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,8,0,0,0,0,9,0,0,0,0,10,11,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(12,-7,-1),(12,-7,1),(0,-5,-5),(12,-5,5),(12,-1,-7),(12,-1,7),(12,1,-7),(10,1,7),(10,5,-5),(11,5,5),(9,7,-1),(6,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 14 s → gap 3 14 s < 48 → reada (ixa s)=(gap 3 14 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 14) (permitted 14) (lt_of_not_ge expensivea)
   by_cases expensiveb: 48 ≤ gap 3 44 (q 44)
   · have nonnegFine:=fineNonneg q 15
     have nonnega:=nn 14
     omega
   let ixb (s:Fin 64) : Fin 4 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 4))[s.val]?.getD 0
   let readb (c:Fin 4) : ℤ × ℤ × ℤ := (#[(3,-7,-5),(0,-7,5),(1,-5,-7),(4,5,-7)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 44 s → gap 3 44 s < 48 → readb (ixb s)=(gap 3 44 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 44) (permitted 44) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 4), 48 ≤ ((reada a).1 + ((readb b).1))+8*(((reada a).2.1 + (X 55 + ((readb b).2.1 + (X 0))))^2+((reada a).2.2 + (Y 55 + ((readb b).2.2 + (Y 0))))^2) := by
    dsimp only [reada,readb,X,Y]
    decide +kernel
   have observed:=core (ixa (q 14)) (ixb (q 44))
   rw [repa,repb] at observed
   have members:labels 15=({14,29,44,59}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 15=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (14:(Fin 64)) ∉ ({29,44,59} : Finset (Fin 64))), Finset.sum_insert (by decide : (29:(Fin 64)) ∉ ({44,59} : Finset (Fin 64))), Finset.sum_insert (by decide : (44:(Fin 64)) ∉ ({59} : Finset (Fin 64))), Finset.sum_singleton,h30,h60] using observed
  have invoice20: 329 ≤ (gap 3 19 (q 19) + (gap 3 39 (q 39)))+centroid q 20 := by
   by_cases expensivea: 329 ≤ gap 3 19 (q 19)
   · have nonnegFine:=fineNonneg q 20
     have nonnegb:=nn 39
     omega
   let ixa (s:Fin 64) : Fin 27 := (#[0,0,1,2,3,4,5,0,6,7,0,0,0,0,8,9,10,0,0,0,0,0,0,11,12,0,0,0,0,0,0,13,14,0,0,0,0,0,0,15,16,0,0,0,0,0,0,17,18,19,0,0,0,0,20,0,0,21,22,23,24,25,26,0]:Array (Fin 27))[s.val]?.getD 0
   let reada (c:Fin 27) : ℤ × ℤ × ℤ := (#[(17,-7,-5),(4,-7,-3),(256,-7,-1),(256,-7,1),(4,-7,3),(14,-7,5),(15,-5,-7),(244,-5,-5),(256,-5,5),(71,-5,7),(4,-3,-7),(1,-3,7),(256,-1,-7),(256,-1,7),(256,1,-7),(254,1,7),(4,3,-7),(0,3,7),(18,5,-7),(254,5,-5),(255,5,5),(75,7,-5),(4,7,-3),(253,7,-1),(250,7,1),(0,7,3),(72,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 19 s → gap 3 19 s < 329 → reada (ixa s)=(gap 3 19 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 19) (permitted 19) (lt_of_not_ge expensivea)
   by_cases expensiveb: 329 ≤ gap 3 39 (q 39)
   · have nonnegFine:=fineNonneg q 20
     have nonnega:=nn 19
     omega
   let ixb (s:Fin 64) : Fin 10 := (#[0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,6,7,0,0,0,0,8,9]:Array (Fin 10))[s.val]?.getD 0
   let readb (c:Fin 10) : ℤ × ℤ × ℤ := (#[(3,-7,-5),(0,-7,5),(154,-7,7),(1,-5,-7),(57,-5,7),(4,5,-7),(154,7,-7),(61,7,-5),(58,7,5),(154,7,7)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 39 s → gap 3 39 s < 329 → readb (ixb s)=(gap 3 39 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 39) (permitted 39) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 27)(b:Fin 10), 329 ≤ ((reada a).1 + ((readb b).1))+8*(((reada a).2.1 + ((readb b).2.1 + (X 0)))^2+((reada a).2.2 + ((readb b).2.2 + (Y 0)))^2) := by
    dsimp only [reada,readb,X,Y]
    decide +kernel
   have observed:=core (ixa (q 19)) (ixb (q 39))
   rw [repa,repb] at observed
   have members:labels 20=({19,39,59}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 20=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (19:(Fin 64)) ∉ ({39,59} : Finset (Fin 64))), Finset.sum_insert (by decide : (39:(Fin 64)) ∉ ({59} : Finset (Fin 64))), Finset.sum_singleton,h60] using observed
  have invoice21: 339 ≤ (gap 3 20 (q 20) + (gap 3 41 (q 41) + (gap 3 62 (q 62))))+centroid q 21 := by
   by_cases expensivea: 339 ≤ gap 3 20 (q 20)
   · have nonnegFine:=fineNonneg q 21
     have nonnegb:=nn 41
     have nonnegc:=nn 62
     omega
   let ixa (s:Fin 64) : Fin 20 := (#[0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,6,0,0,0,0,0,0,7,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,12,0,0,0,0,0,0,13,0,14,0,0,0,0,15,0,0,0,16,17,18,19,0,0]:Array (Fin 20))[s.val]?.getD 0
   let reada (c:Fin 20) : ℤ × ℤ × ℤ := (#[(4,-7,-3),(32,-7,-1),(32,-7,1),(4,-7,3),(20,-5,-5),(32,-5,5),(4,-3,-7),(1,-3,7),(32,-1,-7),(32,-1,7),(32,1,-7),(30,1,7),(4,3,-7),(0,3,7),(30,5,-5),(31,5,5),(4,7,-3),(29,7,-1),(26,7,1),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 20 s → gap 3 20 s < 339 → reada (ixa s)=(gap 3 20 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 20) (permitted 20) (lt_of_not_ge expensivea)
   by_cases expensiveb: 339 ≤ gap 3 41 (q 41)
   · have nonnegFine:=fineNonneg q 21
     have nonnega:=nn 20
     have nonnegc:=nn 62
     omega
   let ixb (s:Fin 64) : Fin 10 := (#[0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,6,7,0,0,0,0,8,9]:Array (Fin 10))[s.val]?.getD 0
   let readb (c:Fin 10) : ℤ × ℤ × ℤ := (#[(233,-7,-5),(230,-7,5),(0,-7,7),(231,-5,-7),(287,-5,7),(234,5,-7),(0,7,-7),(291,7,-5),(288,7,5),(0,7,7)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 41 s → gap 3 41 s < 339 → readb (ixb s)=(gap 3 41 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 41) (permitted 41) (lt_of_not_ge expensiveb)
   by_cases expensivec: 339 ≤ gap 3 62 (q 62)
   · have nonnegFine:=fineNonneg q 21
     have nonnega:=nn 20
     have nonnegb:=nn 41
     omega
   let ixc (s:Fin 64) : Fin 15 := (#[0,0,1,0,0,2,3,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,0,0,11,12,0,0,13,14,0]:Array (Fin 15))[s.val]?.getD 0
   let readc (c:Fin 15) : ℤ × ℤ × ℤ := (#[(3,-7,-5),(214,-7,-3),(214,-7,3),(0,-7,5),(1,-5,-7),(57,-5,7),(214,-3,-7),(211,-3,7),(214,3,-7),(210,3,7),(4,5,-7),(61,7,-5),(214,7,-3),(210,7,3),(58,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedc:∀s:Fin 64,permit 62 s → gap 3 62 s < 339 → readc (ixc s)=(gap 3 62 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readc,ixc]
    decide +kernel
   have repc:=certifiedc (q 62) (permitted 62) (lt_of_not_ge expensivec)
   have core: ∀(a:Fin 20)(b:Fin 10)(c:Fin 15), 339 ≤ ((reada a).1 + ((readb b).1 + ((readc c).1)))+12*(((reada a).2.1 + ((readb b).2.1 + ((readc c).2.1)))^2+((reada a).2.2 + ((readb b).2.2 + ((readc c).2.2)))^2) := by
    dsimp only [reada,readb,readc]
    decide +kernel
   have observed:=core (ixa (q 20)) (ixb (q 41)) (ixc (q 62))
   rw [repa,repb,repc] at observed
   have members:labels 21=({20,41,62}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 21=12 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (20:(Fin 64)) ∉ ({41,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (41:(Fin 64)) ∉ ({62} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice23: 90 ≤ (gap 3 22 (q 22) + (gap 3 45 (q 45)))+centroid q 23 := by
   by_cases expensivea: 90 ≤ gap 3 22 (q 22)
   · have nonnegFine:=fineNonneg q 23
     have nonnegb:=nn 45
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,4,0,0,5,0,0,0,0,6,0,0,7,0,0,0,0,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(33,-3,-3),(3,-3,-1),(3,-3,1),(33,-3,3),(3,-1,-3),(1,-1,3),(1,1,-3),(0,1,3),(28,3,-3),(0,3,-1),(0,3,1),(31,3,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 22 s → gap 3 22 s < 90 → reada (ixa s)=(gap 3 22 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 22) (permitted 22) (lt_of_not_ge expensivea)
   by_cases expensiveb: 90 ≤ gap 3 45 (q 45)
   · have nonnegFine:=fineNonneg q 23
     have nonnega:=nn 22
     omega
   let ixb (s:Fin 64) : Fin 16 := (#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0]:Array (Fin 16))[s.val]?.getD 0
   let readb (c:Fin 16) : ℤ × ℤ × ℤ := (#[(36,-5,-3),(3,-5,-1),(3,-5,1),(36,-5,3),(36,-3,-5),(36,-3,5),(2,-1,-5),(2,-1,5),(3,1,-5),(1,1,5),(36,3,-5),(36,3,5),(35,5,-3),(0,5,-1),(0,5,1),(34,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 45 s → gap 3 45 s < 90 → readb (ixb s)=(gap 3 45 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 45) (permitted 45) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 16), 90 ≤ ((reada a).1 + ((readb b).1))+22*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 22)) (ixb (q 45))
   rw [repa,repb] at observed
   have members:labels 23=({22,45}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 23=22 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (22:(Fin 64)) ∉ ({45} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice24: 61 ≤ (gap 3 23 (q 23) + (gap 3 47 (q 47)))+centroid q 24 := by
   by_cases expensivea: 61 ≤ gap 3 23 (q 23)
   · have nonnegFine:=fineNonneg q 24
     have nonnegb:=nn 47
     omega
   let ixa (s:Fin 64) : Fin 6 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0]:Array (Fin 6))[s.val]?.getD 0
   let reada (c:Fin 6) : ℤ × ℤ × ℤ := (#[(3,-7,-5),(0,-7,5),(1,-5,-7),(57,-5,7),(4,5,-7),(58,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 23 s → gap 3 23 s < 61 → reada (ixa s)=(gap 3 23 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 23) (permitted 23) (lt_of_not_ge expensivea)
   by_cases expensiveb: 61 ≤ gap 3 47 (q 47)
   · have nonnegFine:=fineNonneg q 24
     have nonnega:=nn 23
     omega
   let ixb (s:Fin 64) : Fin 6 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0]:Array (Fin 6))[s.val]?.getD 0
   let readb (c:Fin 6) : ℤ × ℤ × ℤ := (#[(3,-7,-5),(0,-7,5),(1,-5,-7),(57,-5,7),(4,5,-7),(58,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 47 s → gap 3 47 s < 61 → readb (ixb s)=(gap 3 47 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 47) (permitted 47) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 6)(b:Fin 6), 61 ≤ ((reada a).1 + ((readb b).1))+8*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 23)) (ixb (q 47))
   rw [repa,repb] at observed
   have members:labels 24=({23,47}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 24=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (23:(Fin 64)) ∉ ({47} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice25: 82 ≤ (gap 3 24 (q 24) + (gap 3 49 (q 49)))+centroid q 25 := by
   by_cases expensivea: 82 ≤ gap 3 24 (q 24)
   · have nonnegFine:=fineNonneg q 25
     have nonnegb:=nn 49
     omega
   let ixa (s:Fin 64) : Fin 16 := (#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0]:Array (Fin 16))[s.val]?.getD 0
   let reada (c:Fin 16) : ℤ × ℤ × ℤ := (#[(2,-5,-3),(65,-5,-1),(65,-5,1),(2,-5,3),(2,-3,-5),(2,-3,5),(64,-1,-5),(64,-1,5),(65,1,-5),(63,1,5),(2,3,-5),(2,3,5),(1,5,-3),(62,5,-1),(62,5,1),(0,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 24 s → gap 3 24 s < 82 → reada (ixa s)=(gap 3 24 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 24) (permitted 24) (lt_of_not_ge expensivea)
   by_cases expensiveb: 82 ≤ gap 3 49 (q 49)
   · have nonnegFine:=fineNonneg q 25
     have nonnega:=nn 24
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,6,0,0,7,0,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(4,-7,-3),(4,-7,3),(4,-3,-7),(1,-3,7),(4,3,-7),(0,3,7),(4,7,-3),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 49 s → gap 3 49 s < 82 → readb (ixb s)=(gap 3 49 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 49) (permitted 49) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 16)(b:Fin 8), 82 ≤ ((reada a).1 + ((readb b).1))+20*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 24)) (ixb (q 49))
   rw [repa,repb] at observed
   have members:labels 25=({24,49}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 25=20 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (24:(Fin 64)) ∉ ({49} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice26: 58 ≤ (gap 3 25 (q 25) + (gap 3 51 (q 51)))+centroid q 26 := by
   by_cases expensivea: 58 ≤ gap 3 25 (q 25)
   · have nonnegFine:=fineNonneg q 26
     have nonnegb:=nn 51
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,1,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,8,0,0,0,0,9,0,0,0,0,10,11,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(12,-7,-1),(12,-7,1),(0,-5,-5),(12,-5,5),(12,-1,-7),(12,-1,7),(12,1,-7),(10,1,7),(10,5,-5),(11,5,5),(9,7,-1),(6,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 25 s → gap 3 25 s < 58 → reada (ixa s)=(gap 3 25 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 25) (permitted 25) (lt_of_not_ge expensivea)
   by_cases expensiveb: 58 ≤ gap 3 51 (q 51)
   · have nonnegFine:=fineNonneg q 26
     have nonnega:=nn 25
     omega
   let ixb (s:Fin 64) : Fin 9 := (#[0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,7,0,0,8,0,0]:Array (Fin 9))[s.val]?.getD 0
   let readb (c:Fin 9) : ℤ × ℤ × ℤ := (#[(4,-7,-3),(4,-7,3),(52,-5,-5),(4,-3,-7),(1,-3,7),(4,3,-7),(0,3,7),(4,7,-3),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 51 s → gap 3 51 s < 58 → readb (ixb s)=(gap 3 51 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 51) (permitted 51) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 9), 58 ≤ ((reada a).1 + ((readb b).1))+12*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 25)) (ixb (q 51))
   rw [repa,repb] at observed
   have members:labels 26=({25,51}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 26=12 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (25:(Fin 64)) ∉ ({51} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice27: 82 ≤ (gap 3 26 (q 26) + (gap 3 53 (q 53)))+centroid q 27 := by
   by_cases expensivea: 82 ≤ gap 3 26 (q 26)
   · have nonnegFine:=fineNonneg q 27
     have nonnegb:=nn 53
     omega
   let ixa (s:Fin 64) : Fin 20 := (#[0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,6,0,0,0,0,0,0,7,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,12,0,0,0,0,0,0,13,0,14,0,0,0,0,15,0,0,0,16,17,18,19,0,0]:Array (Fin 20))[s.val]?.getD 0
   let reada (c:Fin 20) : ℤ × ℤ × ℤ := (#[(80,-7,-3),(12,-7,-1),(12,-7,1),(80,-7,3),(0,-5,-5),(12,-5,5),(80,-3,-7),(77,-3,7),(12,-1,-7),(12,-1,7),(12,1,-7),(10,1,7),(80,3,-7),(76,3,7),(10,5,-5),(11,5,5),(80,7,-3),(9,7,-1),(6,7,1),(76,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 26 s → gap 3 26 s < 82 → reada (ixa s)=(gap 3 26 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 26) (permitted 26) (lt_of_not_ge expensivea)
   by_cases expensiveb: 82 ≤ gap 3 53 (q 53)
   · have nonnegFine:=fineNonneg q 27
     have nonnega:=nn 26
     omega
   let ixb (s:Fin 64) : Fin 7 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,5,0,0,0,0,6,0]:Array (Fin 7))[s.val]?.getD 0
   let readb (c:Fin 7) : ℤ × ℤ × ℤ := (#[(3,-7,-5),(0,-7,5),(1,-5,-7),(57,-5,7),(4,5,-7),(61,7,-5),(58,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 53 s → gap 3 53 s < 82 → readb (ixb s)=(gap 3 53 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 53) (permitted 53) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 20)(b:Fin 7), 82 ≤ ((reada a).1 + ((readb b).1))+18*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 26)) (ixb (q 53))
   rw [repa,repb] at observed
   have members:labels 27=({26,53}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 27=18 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (26:(Fin 64)) ∉ ({53} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice28: 58 ≤ (gap 3 27 (q 27) + (gap 3 55 (q 55)))+centroid q 28 := by
   by_cases expensivea: 58 ≤ gap 3 27 (q 27)
   · have nonnegFine:=fineNonneg q 28
     have nonnegb:=nn 55
     omega
   let ixa (s:Fin 64) : Fin 5 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 5))[s.val]?.getD 0
   let reada (c:Fin 5) : ℤ × ℤ × ℤ := (#[(3,-7,-5),(0,-7,5),(1,-5,-7),(57,-5,7),(4,5,-7)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 27 s → gap 3 27 s < 58 → reada (ixa s)=(gap 3 27 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 27) (permitted 27) (lt_of_not_ge expensivea)
   by_cases expensiveb: 58 ≤ gap 3 55 (q 55)
   · have nonnegFine:=fineNonneg q 28
     have nonnega:=nn 27
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,6,0,0,0,0,0,0,7]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(3,-7,-5),(0,-7,5),(10,-7,7),(1,-5,-7),(57,-5,7),(4,5,-7),(10,7,-7),(10,7,7)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 55 s → gap 3 55 s < 58 → readb (ixb s)=(gap 3 55 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 55) (permitted 55) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 5)(b:Fin 8), 58 ≤ ((reada a).1 + ((readb b).1))+12*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 27)) (ixb (q 55))
   rw [repa,repb] at observed
   have members:labels 28=({27,55}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 28=12 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (27:(Fin 64)) ∉ ({55} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice29: 65 ≤ (gap 3 28 (q 28) + (gap 3 57 (q 57)))+centroid q 29 := by
   by_cases expensivea: 65 ≤ gap 3 28 (q 28)
   · have nonnegFine:=fineNonneg q 29
     have nonnegb:=nn 57
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,0,8,0,0,9,0,0,0,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(3,-5,-1),(3,-5,1),(19,-3,-3),(19,-3,3),(2,-1,-5),(2,-1,5),(3,1,-5),(1,1,5),(14,3,-3),(17,3,3),(0,5,-1),(0,5,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 28 s → gap 3 28 s < 65 → reada (ixa s)=(gap 3 28 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 28) (permitted 28) (lt_of_not_ge expensivea)
   by_cases expensiveb: 65 ≤ gap 3 57 (q 57)
   · have nonnegFine:=fineNonneg q 29
     have nonnega:=nn 28
     omega
   let ixb (s:Fin 64) : Fin 13 := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,3,0,0,4,0,0,0,0,5,0,0,0,0,0,0,0,6,0,0,7,0,0,0,0,8,0,0,0,9,10,11,12,0,0,0,0,0,0,0,0,0,0]:Array (Fin 13))[s.val]?.getD 0
   let readb (c:Fin 13) : ℤ × ℤ × ℤ := (#[(2,-5,-3),(2,-5,3),(2,-3,-5),(2,-3,5),(64,-1,-5),(64,-1,5),(63,1,5),(2,3,-5),(2,3,5),(1,5,-3),(62,5,-1),(62,5,1),(0,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 57 s → gap 3 57 s < 65 → readb (ixb s)=(gap 3 57 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 57) (permitted 57) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 13), 65 ≤ ((reada a).1 + ((readb b).1))+28*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 28)) (ixb (q 57))
   rw [repa,repb] at observed
   have members:labels 29=({28,57}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 29=28 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (28:(Fin 64)) ∉ ({57} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice30: 32 ≤ centroid q 30 := by
   have core: 32 ≤ 8*((X 55 + (X 0))^2+(Y 55 + (Y 0))^2) := by
    dsimp only [X,Y]
    decide +kernel
   have observed:=core
   have members:labels 30=({29,59}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 30=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (29:(Fin 64)) ∉ ({59} : Finset (Fin 64))), Finset.sum_singleton,h30,h60] using observed
  have invoice31: 97 ≤ (gap 3 30 (q 30) + (gap 3 61 (q 61)))+centroid q 31 := by
   by_cases expensivea: 97 ≤ gap 3 30 (q 30)
   · have nonnegFine:=fineNonneg q 31
     have nonnegb:=nn 61
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,0,8,0,0,9,0,0,0,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(3,-5,-1),(3,-5,1),(51,-3,-3),(51,-3,3),(2,-1,-5),(2,-1,5),(3,1,-5),(1,1,5),(46,3,-3),(49,3,3),(0,5,-1),(0,5,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 30 s → gap 3 30 s < 97 → reada (ixa s)=(gap 3 30 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 30) (permitted 30) (lt_of_not_ge expensivea)
   by_cases expensiveb: 97 ≤ gap 3 61 (q 61)
   · have nonnegFine:=fineNonneg q 31
     have nonnega:=nn 30
     omega
   let ixb (s:Fin 64) : Fin 25 := (#[0,0,0,0,1,0,0,0,0,2,3,0,0,4,5,0,0,6,0,0,0,0,7,0,8,9,0,0,0,0,10,11,12,0,0,0,0,0,13,14,0,15,0,0,0,0,16,0,0,17,18,19,20,21,22,0,0,0,0,23,24,0,0,0]:Array (Fin 25))[s.val]?.getD 0
   let readb (c:Fin 25) : ℤ × ℤ × ℤ := (#[(66,-7,-1),(66,-7,1),(54,-5,-5),(2,-5,-3),(2,-5,3),(66,-5,5),(2,-3,-5),(2,-3,5),(66,-1,-7),(96,-1,-5),(96,-1,5),(66,-1,7),(66,1,-7),(95,1,5),(64,1,7),(2,3,-5),(2,3,5),(64,5,-5),(1,5,-3),(94,5,-1),(94,5,1),(0,5,3),(65,5,5),(63,7,-1),(60,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 61 s → gap 3 61 s < 97 → readb (ixb s)=(gap 3 61 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 61) (permitted 61) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 25), 97 ≤ ((reada a).1 + ((readb b).1))+30*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 30)) (ixb (q 61))
   rw [repa,repb] at observed
   have members:labels 31=({30,61}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 31=30 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (30:(Fin 64)) ∉ ({61} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have unpack_rows (f:(Fin 64) → ℤ) : (∑i ∈ ({14,19,20,22,23,24,25,26,27,28,30,39,41,44,45,47,49,51,53,55,57,61,62}:Finset (Fin 64)),f i)=f 14 + (f 19 + (f 20 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26 + (f 27 + (f 28 + (f 30 + (f 39 + (f 41 + (f 44 + (f 45 + (f 47 + (f 49 + (f 51 + (f 53 + (f 55 + (f 57 + (f 61 + (f 62)))))))))))))))))))))) := by
   simp only [Finset.sum_insert (by decide : (14:(Fin 64)) ∉ ({19,20,22,23,24,25,26,27,28,30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (19:(Fin 64)) ∉ ({20,22,23,24,25,26,27,28,30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (20:(Fin 64)) ∉ ({22,23,24,25,26,27,28,30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (22:(Fin 64)) ∉ ({23,24,25,26,27,28,30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (23:(Fin 64)) ∉ ({24,25,26,27,28,30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (24:(Fin 64)) ∉ ({25,26,27,28,30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (25:(Fin 64)) ∉ ({26,27,28,30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (26:(Fin 64)) ∉ ({27,28,30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (27:(Fin 64)) ∉ ({28,30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (28:(Fin 64)) ∉ ({30,39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (30:(Fin 64)) ∉ ({39,41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (39:(Fin 64)) ∉ ({41,44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (41:(Fin 64)) ∉ ({44,45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (44:(Fin 64)) ∉ ({45,47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (45:(Fin 64)) ∉ ({47,49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (47:(Fin 64)) ∉ ({49,51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (49:(Fin 64)) ∉ ({51,53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (51:(Fin 64)) ∉ ({53,55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (53:(Fin 64)) ∉ ({55,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (55:(Fin 64)) ∉ ({57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (57:(Fin 64)) ∉ ({61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (61:(Fin 64)) ∉ ({62} : Finset (Fin 64))), Finset.sum_singleton]
  have unpack_fines (f:ℕ → ℤ) : (∑i ∈ ({15,20,21,23,24,25,26,27,28,29,30,31}:Finset ℕ),f i)=f 15 + (f 20 + (f 21 + (f 23 + (f 24 + (f 25 + (f 26 + (f 27 + (f 28 + (f 29 + (f 30 + (f 31))))))))))) := by
   simp only [Finset.sum_insert (by decide : (15:ℕ) ∉ ({20,21,23,24,25,26,27,28,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (20:ℕ) ∉ ({21,23,24,25,26,27,28,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (21:ℕ) ∉ ({23,24,25,26,27,28,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (23:ℕ) ∉ ({24,25,26,27,28,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (24:ℕ) ∉ ({25,26,27,28,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (25:ℕ) ∉ ({26,27,28,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (26:ℕ) ∉ ({27,28,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (27:ℕ) ∉ ({28,29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (28:ℕ) ∉ ({29,30,31} : Finset ℕ)), Finset.sum_insert (by decide : (29:ℕ) ∉ ({30,31} : Finset ℕ)), Finset.sum_insert (by decide : (30:ℕ) ∉ ({31} : Finset ℕ)), Finset.sum_singleton]
  have paid:=Finset.sum_le_univ_sum_of_nonneg (s:=({14,19,20,22,23,24,25,26,27,28,30,39,41,44,45,47,49,51,53,55,57,61,62}:Finset (Fin 64))) nn
  rw [unpack_rows] at paid
  have deductions:=Finset.sum_le_sum_of_subset_of_nonneg (f:=centroid q)
   (show ({15,20,21,23,24,25,26,27,28,29,30,31}:Finset ℕ) ⊆ Icc 1 32 by decide) (fun d _ _=>fineNonneg q d)
  rw [unpack_fines] at deductions
  change (∑i:Fin 64,radialWeight i*radial q i)-∑d∈Icc 1 32,centroid q d ≤ _
  omega
 have stage4 (q:Equiv.Perm (Fin 64)) (h60 : q 59=0) (h30 : q 29=63) (bad : R (q 47) ≠ 98) : funds q ≤ 550465 := by
  let permit (i s:Fin 64) : Prop := (i=59 ↔ s=0) ∧ (i=29 ↔ s=63) ∧ (i=47 → R s ≠ 98) ∧ True
  have at60 (i:Fin 64) : (i=59 ↔ q i=0) := ⟨fun h=>(congrArg q h).trans h60,fun h=>q.injective (h.trans h60.symm)⟩
  have at30 (i:Fin 64) : (i=29 ↔ q i=63) := ⟨fun h=>(congrArg q h).trans h30,fun h=>q.injective (h.trans h30.symm)⟩
  have guard (i:Fin 64) : (i=47 → R (q i) ≠ 98) := by
   rintro rfl
   exact bad
  have permitted (i:Fin 64) : permit i (q i) := ⟨at60 i,at30 i,guard i,True.intro⟩
  have allowed : ∀i s:Fin 64, permit i s → 0 ≤ gap 4 i s := by
   dsimp only [permit,gap,row,tariff,W,R,X,Y]
   decide +kernel
  have nn (i:Fin 64) : 0 ≤ gap 4 i (q i) := allowed i _ (permitted i)
  have money:bank 4=551793 := by
   dsimp only [bank,row,tariff]
   decide +kernel
  have bal:=balance q 4
  rw [money] at bal
  have invoice15: 33 ≤ (gap 4 14 (q 14) + (gap 4 44 (q 44)))+centroid q 15 := by
   by_cases expensivea: 33 ≤ gap 4 14 (q 14)
   · have nonnegFine:=fineNonneg q 15
     have nonnegb:=nn 44
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,1,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,8,0,0,0,0,9,0,0,0,0,10,11,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(1,-7,-1),(1,-7,1),(1,-5,-5),(1,-5,5),(1,-1,-7),(1,-1,7),(1,1,-7),(0,1,7),(1,5,-5),(0,5,5),(0,7,-1),(0,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 14 s → gap 4 14 s < 33 → reada (ixa s)=(gap 4 14 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 14) (permitted 14) (lt_of_not_ge expensivea)
   by_cases expensiveb: 33 ≤ gap 4 44 (q 44)
   · have nonnegFine:=fineNonneg q 15
     have nonnega:=nn 14
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,6,0,0,0,0,7,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(1,-7,-5),(1,-7,5),(1,-5,-7),(0,-5,7),(0,5,-7),(0,5,7),(0,7,-5),(0,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 44 s → gap 4 44 s < 33 → readb (ixb s)=(gap 4 44 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 44) (permitted 44) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 8), 33 ≤ ((reada a).1 + ((readb b).1))+8*(((reada a).2.1 + (X 63 + ((readb b).2.1 + (X 0))))^2+((reada a).2.2 + (Y 63 + ((readb b).2.2 + (Y 0))))^2) := by
    dsimp only [reada,readb,X,Y]
    decide +kernel
   have observed:=core (ixa (q 14)) (ixb (q 44))
   rw [repa,repb] at observed
   have members:labels 15=({14,29,44,59}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 15=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (14:(Fin 64)) ∉ ({29,44,59} : Finset (Fin 64))), Finset.sum_insert (by decide : (29:(Fin 64)) ∉ ({44,59} : Finset (Fin 64))), Finset.sum_insert (by decide : (44:(Fin 64)) ∉ ({59} : Finset (Fin 64))), Finset.sum_singleton,h30,h60] using observed
  have invoice17: 32 ≤ centroid q 17 := by
   have members:labels 17=({16,33,50}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 17=16 := by decide
   simp only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (16:(Fin 64)) ∉ ({33,50} : Finset (Fin 64))), Finset.sum_insert (by decide : (33:(Fin 64)) ∉ ({50} : Finset (Fin 64))), Finset.sum_singleton]
   linarith only [tripleUnits (q 16) (q 33) (q 50)]
  have invoice18: 204 ≤ (gap 4 17 (q 17) + (gap 4 35 (q 35) + (gap 4 53 (q 53))))+centroid q 18 := by
   by_cases expensivea: 204 ≤ gap 4 17 (q 17)
   · have nonnegFine:=fineNonneg q 18
     have nonnegb:=nn 35
     have nonnegc:=nn 53
     omega
   let ixa (s:Fin 64) : Fin 28 := (#[0,0,1,2,3,4,5,0,6,7,0,0,0,0,8,9,10,0,0,0,0,0,0,11,12,0,0,0,0,0,0,13,14,0,0,0,0,0,0,15,16,0,0,0,0,0,0,17,18,19,0,0,0,0,20,21,0,22,23,24,25,26,27,0]:Array (Fin 28))[s.val]?.getD 0
   let reada (c:Fin 28) : ℤ × ℤ × ℤ := (#[(128,-7,-5),(0,-7,-3),(200,-7,-1),(200,-7,1),(0,-7,3),(128,-7,5),(128,-5,-7),(200,-5,-5),(200,-5,5),(127,-5,7),(0,-3,-7),(0,-3,7),(200,-1,-7),(200,-1,7),(200,1,-7),(199,1,7),(0,3,-7),(0,3,7),(127,5,-7),(200,5,-5),(199,5,5),(127,5,7),(127,7,-5),(0,7,-3),(199,7,-1),(199,7,1),(0,7,3),(127,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 17 s → gap 4 17 s < 204 → reada (ixa s)=(gap 4 17 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 17) (permitted 17) (lt_of_not_ge expensivea)
   by_cases expensiveb: 204 ≤ gap 4 35 (q 35)
   · have nonnegFine:=fineNonneg q 18
     have nonnega:=nn 17
     have nonnegc:=nn 53
     omega
   let ixb (s:Fin 64) : Fin 10 := (#[0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,6,7,8,0,0,0,0,9,0]:Array (Fin 10))[s.val]?.getD 0
   let readb (c:Fin 10) : ℤ × ℤ × ℤ := (#[(145,-7,-5),(145,-7,5),(0,-7,7),(145,-5,-7),(144,-5,7),(144,5,-7),(144,5,7),(0,7,-7),(144,7,-5),(144,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 35 s → gap 4 35 s < 204 → readb (ixb s)=(gap 4 35 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 35) (permitted 35) (lt_of_not_ge expensiveb)
   by_cases expensivec: 204 ≤ gap 4 53 (q 53)
   · have nonnegFine:=fineNonneg q 18
     have nonnega:=nn 17
     have nonnegb:=nn 35
     omega
   let ixc (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,6,0,0,0,0,7,0]:Array (Fin 8))[s.val]?.getD 0
   let readc (c:Fin 8) : ℤ × ℤ × ℤ := (#[(1,-7,-5),(1,-7,5),(1,-5,-7),(0,-5,7),(0,5,-7),(0,5,7),(0,7,-5),(0,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedc:∀s:Fin 64,permit 53 s → gap 4 53 s < 204 → readc (ixc s)=(gap 4 53 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readc,ixc]
    decide +kernel
   have repc:=certifiedc (q 53) (permitted 53) (lt_of_not_ge expensivec)
   have core: ∀(a:Fin 28)(b:Fin 10)(c:Fin 8), 204 ≤ ((reada a).1 + ((readb b).1 + ((readc c).1)))+6*(((reada a).2.1 + ((readb b).2.1 + ((readc c).2.1)))^2+((reada a).2.2 + ((readb b).2.2 + ((readc c).2.2)))^2) := by
    dsimp only [reada,readb,readc]
    decide +kernel
   have observed:=core (ixa (q 17)) (ixb (q 35)) (ixc (q 53))
   rw [repa,repb,repc] at observed
   have members:labels 18=({17,35,53}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 18=6 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (17:(Fin 64)) ∉ ({35,53} : Finset (Fin 64))), Finset.sum_insert (by decide : (35:(Fin 64)) ∉ ({53} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice19: 36 ≤ centroid q 19 := by
   have members:labels 19=({18,37,56}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 19=18 := by decide
   simp only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (18:(Fin 64)) ∉ ({37,56} : Finset (Fin 64))), Finset.sum_insert (by decide : (37:(Fin 64)) ∉ ({56} : Finset (Fin 64))), Finset.sum_singleton]
   linarith only [tripleUnits (q 18) (q 37) (q 56)]
  have invoice20: 272 ≤ (gap 4 19 (q 19) + (gap 4 39 (q 39)))+centroid q 20 := by
   by_cases expensivea: 272 ≤ gap 4 19 (q 19)
   · have nonnegFine:=fineNonneg q 20
     have nonnegb:=nn 39
     omega
   let ixa (s:Fin 64) : Fin 28 := (#[0,0,1,2,3,4,5,0,6,7,0,0,0,0,8,9,10,0,0,0,0,0,0,11,12,0,0,0,0,0,0,13,14,0,0,0,0,0,0,15,16,0,0,0,0,0,0,17,18,19,0,0,0,0,20,21,0,22,23,24,25,26,27,0]:Array (Fin 28))[s.val]?.getD 0
   let reada (c:Fin 28) : ℤ × ℤ × ℤ := (#[(32,-7,-5),(0,-7,-3),(248,-7,-1),(248,-7,1),(0,-7,3),(32,-7,5),(32,-5,-7),(248,-5,-5),(248,-5,5),(31,-5,7),(0,-3,-7),(0,-3,7),(248,-1,-7),(248,-1,7),(248,1,-7),(247,1,7),(0,3,-7),(0,3,7),(31,5,-7),(248,5,-5),(247,5,5),(31,5,7),(31,7,-5),(0,7,-3),(247,7,-1),(247,7,1),(0,7,3),(31,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 19 s → gap 4 19 s < 272 → reada (ixa s)=(gap 4 19 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 19) (permitted 19) (lt_of_not_ge expensivea)
   by_cases expensiveb: 272 ≤ gap 4 39 (q 39)
   · have nonnegFine:=fineNonneg q 20
     have nonnega:=nn 19
     omega
   let ixb (s:Fin 64) : Fin 10 := (#[0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,6,7,8,0,0,0,0,9,0]:Array (Fin 10))[s.val]?.getD 0
   let readb (c:Fin 10) : ℤ × ℤ × ℤ := (#[(1,-7,-5),(1,-7,5),(192,-7,7),(1,-5,-7),(0,-5,7),(0,5,-7),(0,5,7),(192,7,-7),(0,7,-5),(0,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 39 s → gap 4 39 s < 272 → readb (ixb s)=(gap 4 39 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 39) (permitted 39) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 28)(b:Fin 10), 272 ≤ ((reada a).1 + ((readb b).1))+8*(((reada a).2.1 + ((readb b).2.1 + (X 0)))^2+((reada a).2.2 + ((readb b).2.2 + (Y 0)))^2) := by
    dsimp only [reada,readb,X,Y]
    decide +kernel
   have observed:=core (ixa (q 19)) (ixb (q 39))
   rw [repa,repb] at observed
   have members:labels 20=({19,39,59}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 20=8 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (19:(Fin 64)) ∉ ({39,59} : Finset (Fin 64))), Finset.sum_insert (by decide : (39:(Fin 64)) ∉ ({59} : Finset (Fin 64))), Finset.sum_singleton,h60] using observed
  have invoice21: 335 ≤ (gap 4 20 (q 20) + (gap 4 41 (q 41) + (gap 4 62 (q 62))))+centroid q 21 := by
   by_cases expensivea: 335 ≤ gap 4 20 (q 20)
   · have nonnegFine:=fineNonneg q 21
     have nonnegb:=nn 41
     have nonnegc:=nn 62
     omega
   let ixa (s:Fin 64) : Fin 20 := (#[0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,6,0,0,0,0,0,0,7,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,12,0,0,0,0,0,0,13,0,14,0,0,0,0,15,0,0,0,16,17,18,19,0,0]:Array (Fin 20))[s.val]?.getD 0
   let reada (c:Fin 20) : ℤ × ℤ × ℤ := (#[(0,-7,-3),(24,-7,-1),(24,-7,1),(0,-7,3),(24,-5,-5),(24,-5,5),(0,-3,-7),(0,-3,7),(24,-1,-7),(24,-1,7),(24,1,-7),(23,1,7),(0,3,-7),(0,3,7),(24,5,-5),(23,5,5),(0,7,-3),(23,7,-1),(23,7,1),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 20 s → gap 4 20 s < 335 → reada (ixa s)=(gap 4 20 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 20) (permitted 20) (lt_of_not_ge expensivea)
   by_cases expensiveb: 335 ≤ gap 4 41 (q 41)
   · have nonnegFine:=fineNonneg q 21
     have nonnega:=nn 20
     have nonnegc:=nn 62
     omega
   let ixb (s:Fin 64) : Fin 10 := (#[0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,6,7,8,0,0,0,0,9,0]:Array (Fin 10))[s.val]?.getD 0
   let readb (c:Fin 10) : ℤ × ℤ × ℤ := (#[(193,-7,-5),(193,-7,5),(0,-7,7),(193,-5,-7),(192,-5,7),(192,5,-7),(192,5,7),(0,7,-7),(192,7,-5),(192,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 41 s → gap 4 41 s < 335 → readb (ixb s)=(gap 4 41 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 41) (permitted 41) (lt_of_not_ge expensiveb)
   by_cases expensivec: 335 ≤ gap 4 62 (q 62)
   · have nonnegFine:=fineNonneg q 21
     have nonnega:=nn 20
     have nonnegb:=nn 41
     omega
   let ixc (s:Fin 64) : Fin 16 := (#[0,0,1,0,0,2,3,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,0,12,13,0,0,14,15,0]:Array (Fin 16))[s.val]?.getD 0
   let readc (c:Fin 16) : ℤ × ℤ × ℤ := (#[(1,-7,-5),(193,-7,-3),(193,-7,3),(1,-7,5),(1,-5,-7),(0,-5,7),(193,-3,-7),(193,-3,7),(193,3,-7),(193,3,7),(0,5,-7),(0,5,7),(0,7,-5),(193,7,-3),(193,7,3),(0,7,5)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedc:∀s:Fin 64,permit 62 s → gap 4 62 s < 335 → readc (ixc s)=(gap 4 62 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readc,ixc]
    decide +kernel
   have repc:=certifiedc (q 62) (permitted 62) (lt_of_not_ge expensivec)
   have core: ∀(a:Fin 20)(b:Fin 10)(c:Fin 16), 335 ≤ ((reada a).1 + ((readb b).1 + ((readc c).1)))+12*(((reada a).2.1 + ((readb b).2.1 + ((readc c).2.1)))^2+((reada a).2.2 + ((readb b).2.2 + ((readc c).2.2)))^2) := by
    dsimp only [reada,readb,readc]
    decide +kernel
   have observed:=core (ixa (q 20)) (ixb (q 41)) (ixc (q 62))
   rw [repa,repb,repc] at observed
   have members:labels 21=({20,41,62}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 21=12 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (20:(Fin 64)) ∉ ({41,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (41:(Fin 64)) ∉ ({62} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice22: 40 ≤ (gap 4 21 (q 21) + (gap 4 43 (q 43)))+centroid q 22 := by
   by_cases expensivea: 40 ≤ gap 4 21 (q 21)
   · have nonnegFine:=fineNonneg q 22
     have nonnegb:=nn 43
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,1,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,8,0,0,0,0,9,0,0,0,0,10,11,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(1,-7,-1),(1,-7,1),(1,-5,-5),(1,-5,5),(1,-1,-7),(1,-1,7),(1,1,-7),(0,1,7),(1,5,-5),(0,5,5),(0,7,-1),(0,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 21 s → gap 4 21 s < 40 → reada (ixa s)=(gap 4 21 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 21) (permitted 21) (lt_of_not_ge expensivea)
   by_cases expensiveb: 40 ≤ gap 4 43 (q 43)
   · have nonnegFine:=fineNonneg q 22
     have nonnega:=nn 21
     omega
   let ixb (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,0,0,0,0,0,0,6,0,0,0,0,0,0,7,0,0,0,8,9,10,11,0,0]:Array (Fin 12))[s.val]?.getD 0
   let readb (c:Fin 12) : ℤ × ℤ × ℤ := (#[(0,-7,-3),(0,-7,3),(0,-3,-7),(0,-3,7),(39,1,7),(0,3,-7),(0,3,7),(39,5,5),(0,7,-3),(39,7,-1),(39,7,1),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 43 s → gap 4 43 s < 40 → readb (ixb s)=(gap 4 43 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 43) (permitted 43) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 12), 40 ≤ ((reada a).1 + ((readb b).1))+10*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 21)) (ixb (q 43))
   rw [repa,repb] at observed
   have members:labels 22=({21,43}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 22=10 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (21:(Fin 64)) ∉ ({43} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice23: 88 ≤ (gap 4 22 (q 22) + (gap 4 45 (q 45)))+centroid q 23 := by
   by_cases expensivea: 88 ≤ gap 4 22 (q 22)
   · have nonnegFine:=fineNonneg q 23
     have nonnegb:=nn 45
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,4,0,0,5,0,0,0,0,6,0,0,7,0,0,0,0,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(32,-3,-3),(1,-3,-1),(1,-3,1),(33,-3,3),(1,-1,-3),(0,-1,3),(0,1,-3),(0,1,3),(32,3,-3),(0,3,-1),(1,3,1),(32,3,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 22 s → gap 4 22 s < 88 → reada (ixa s)=(gap 4 22 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 22) (permitted 22) (lt_of_not_ge expensivea)
   by_cases expensiveb: 88 ≤ gap 4 45 (q 45)
   · have nonnegFine:=fineNonneg q 23
     have nonnega:=nn 22
     omega
   let ixb (s:Fin 64) : Fin 16 := (#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0]:Array (Fin 16))[s.val]?.getD 0
   let readb (c:Fin 16) : ℤ × ℤ × ℤ := (#[(33,-5,-3),(1,-5,-1),(0,-5,1),(33,-5,3),(33,-3,-5),(33,-3,5),(0,-1,-5),(0,-1,5),(0,1,-5),(0,1,5),(33,3,-5),(32,3,5),(32,5,-3),(0,5,-1),(0,5,1),(32,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 45 s → gap 4 45 s < 88 → readb (ixb s)=(gap 4 45 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 45) (permitted 45) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 16), 88 ≤ ((reada a).1 + ((readb b).1))+22*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 22)) (ixb (q 45))
   rw [repa,repb] at observed
   have members:labels 23=({22,45}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 23=22 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (22:(Fin 64)) ∉ ({45} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice25: 80 ≤ (gap 4 24 (q 24) + (gap 4 49 (q 49)))+centroid q 25 := by
   by_cases expensivea: 80 ≤ gap 4 24 (q 24)
   · have nonnegFine:=fineNonneg q 25
     have nonnegb:=nn 49
     omega
   let ixa (s:Fin 64) : Fin 16 := (#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0]:Array (Fin 16))[s.val]?.getD 0
   let reada (c:Fin 16) : ℤ × ℤ × ℤ := (#[(1,-5,-3),(65,-5,-1),(64,-5,1),(1,-5,3),(1,-3,-5),(1,-3,5),(64,-1,-5),(64,-1,5),(64,1,-5),(64,1,5),(1,3,-5),(0,3,5),(0,5,-3),(64,5,-1),(64,5,1),(0,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 24 s → gap 4 24 s < 80 → reada (ixa s)=(gap 4 24 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 24) (permitted 24) (lt_of_not_ge expensivea)
   by_cases expensiveb: 80 ≤ gap 4 49 (q 49)
   · have nonnegFine:=fineNonneg q 25
     have nonnega:=nn 24
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,6,0,0,7,0,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(0,-7,-3),(0,-7,3),(0,-3,-7),(0,-3,7),(0,3,-7),(0,3,7),(0,7,-3),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 49 s → gap 4 49 s < 80 → readb (ixb s)=(gap 4 49 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 49) (permitted 49) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 16)(b:Fin 8), 80 ≤ ((reada a).1 + ((readb b).1))+20*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 24)) (ixb (q 49))
   rw [repa,repb] at observed
   have members:labels 25=({24,49}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 25=20 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (24:(Fin 64)) ∉ ({49} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice26: 48 ≤ (gap 4 25 (q 25) + (gap 4 51 (q 51)))+centroid q 26 := by
   by_cases expensivea: 48 ≤ gap 4 25 (q 25)
   · have nonnegFine:=fineNonneg q 26
     have nonnegb:=nn 51
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,1,0,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,8,0,0,0,0,9,0,0,0,0,10,11,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(1,-7,-1),(1,-7,1),(1,-5,-5),(1,-5,5),(1,-1,-7),(1,-1,7),(1,1,-7),(0,1,7),(1,5,-5),(0,5,5),(0,7,-1),(0,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 25 s → gap 4 25 s < 48 → reada (ixa s)=(gap 4 25 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 25) (permitted 25) (lt_of_not_ge expensivea)
   by_cases expensiveb: 48 ≤ gap 4 51 (q 51)
   · have nonnegFine:=fineNonneg q 26
     have nonnega:=nn 25
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,6,0,0,7,0,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(0,-7,-3),(0,-7,3),(0,-3,-7),(0,-3,7),(0,3,-7),(0,3,7),(0,7,-3),(0,7,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 51 s → gap 4 51 s < 48 → readb (ixb s)=(gap 4 51 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 51) (permitted 51) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 8), 48 ≤ ((reada a).1 + ((readb b).1))+12*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 25)) (ixb (q 51))
   rw [repa,repb] at observed
   have members:labels 26=({25,51}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 26=12 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (25:(Fin 64)) ∉ ({51} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice29: 64 ≤ (gap 4 28 (q 28) + (gap 4 57 (q 57)))+centroid q 29 := by
   by_cases expensivea: 64 ≤ gap 4 28 (q 28)
   · have nonnegFine:=fineNonneg q 29
     have nonnegb:=nn 57
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,0,8,0,0,9,0,0,0,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(1,-5,-1),(0,-5,1),(16,-3,-3),(17,-3,3),(0,-1,-5),(0,-1,5),(0,1,-5),(0,1,5),(16,3,-3),(16,3,3),(0,5,-1),(0,5,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 28 s → gap 4 28 s < 64 → reada (ixa s)=(gap 4 28 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 28) (permitted 28) (lt_of_not_ge expensivea)
   by_cases expensiveb: 64 ≤ gap 4 57 (q 57)
   · have nonnegFine:=fineNonneg q 29
     have nonnega:=nn 28
     omega
   let ixb (s:Fin 64) : Fin 8 := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,5,0,0,0,6,0,0,7,0,0,0,0,0,0,0,0,0,0]:Array (Fin 8))[s.val]?.getD 0
   let readb (c:Fin 8) : ℤ × ℤ × ℤ := (#[(1,-5,-3),(1,-5,3),(1,-3,-5),(1,-3,5),(1,3,-5),(0,3,5),(0,5,-3),(0,5,3)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 57 s → gap 4 57 s < 64 → readb (ixb s)=(gap 4 57 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 57) (permitted 57) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 8), 64 ≤ ((reada a).1 + ((readb b).1))+28*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 28)) (ixb (q 57))
   rw [repa,repb] at observed
   have members:labels 29=({28,57}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 29=28 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (28:(Fin 64)) ∉ ({57} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have invoice31: 96 ≤ (gap 4 30 (q 30) + (gap 4 61 (q 61)))+centroid q 31 := by
   by_cases expensivea: 96 ≤ gap 4 30 (q 30)
   · have nonnegFine:=fineNonneg q 31
     have nonnegb:=nn 61
     omega
   let ixa (s:Fin 64) : Fin 12 := (#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,0,8,0,0,9,0,0,0,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0]:Array (Fin 12))[s.val]?.getD 0
   let reada (c:Fin 12) : ℤ × ℤ × ℤ := (#[(1,-5,-1),(0,-5,1),(48,-3,-3),(49,-3,3),(0,-1,-5),(0,-1,5),(0,1,-5),(0,1,5),(48,3,-3),(48,3,3),(0,5,-1),(0,5,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifieda:∀s:Fin 64,permit 30 s → gap 4 30 s < 96 → reada (ixa s)=(gap 4 30 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,reada,ixa]
    decide +kernel
   have repa:=certifieda (q 30) (permitted 30) (lt_of_not_ge expensivea)
   by_cases expensiveb: 96 ≤ gap 4 61 (q 61)
   · have nonnegFine:=fineNonneg q 31
     have nonnega:=nn 30
     omega
   let ixb (s:Fin 64) : Fin 20 := (#[0,0,0,0,1,0,0,0,0,2,3,0,0,4,5,0,0,6,0,0,0,0,7,0,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,0,12,0,0,0,0,13,0,0,14,15,0,0,16,17,0,0,0,0,18,19,0,0,0]:Array (Fin 20))[s.val]?.getD 0
   let readb (c:Fin 20) : ℤ × ℤ × ℤ := (#[(65,-7,-1),(65,-7,1),(65,-5,-5),(1,-5,-3),(1,-5,3),(65,-5,5),(1,-3,-5),(1,-3,5),(65,-1,-7),(65,-1,7),(65,1,-7),(64,1,7),(1,3,-5),(0,3,5),(65,5,-5),(0,5,-3),(0,5,3),(64,5,5),(64,7,-1),(64,7,1)]:Array (ℤ × ℤ × ℤ))[c.val]?.getD (0,0,0)
   have certifiedb:∀s:Fin 64,permit 61 s → gap 4 61 s < 96 → readb (ixb s)=(gap 4 61 s,X s,Y s) := by
    dsimp only [permit,gap,row,tariff,W,R,X,Y,readb,ixb]
    decide +kernel
   have repb:=certifiedb (q 61) (permitted 61) (lt_of_not_ge expensiveb)
   have core: ∀(a:Fin 12)(b:Fin 20), 96 ≤ ((reada a).1 + ((readb b).1))+30*(((reada a).2.1 + ((readb b).2.1))^2+((reada a).2.2 + ((readb b).2.2))^2) := by
    dsimp only [reada,readb]
    decide +kernel
   have observed:=core (ixa (q 30)) (ixb (q 61))
   rw [repa,repb] at observed
   have members:labels 31=({30,61}:Finset (Fin 64)) := by
    dsimp only [labels]
    decide +kernel
   have phi:Nat.totient 31=30 := by decide
   simpa only [centroid,members,phi,Nat.cast_ofNat,Finset.sum_insert (by decide : (30:(Fin 64)) ∉ ({61} : Finset (Fin 64))), Finset.sum_singleton] using observed
  have unpack_rows (f:(Fin 64) → ℤ) : (∑i ∈ ({14,17,19,20,21,22,24,25,28,30,35,39,41,43,44,45,49,51,53,57,61,62}:Finset (Fin 64)),f i)=f 14 + (f 17 + (f 19 + (f 20 + (f 21 + (f 22 + (f 24 + (f 25 + (f 28 + (f 30 + (f 35 + (f 39 + (f 41 + (f 43 + (f 44 + (f 45 + (f 49 + (f 51 + (f 53 + (f 57 + (f 61 + (f 62))))))))))))))))))))) := by
   simp only [Finset.sum_insert (by decide : (14:(Fin 64)) ∉ ({17,19,20,21,22,24,25,28,30,35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (17:(Fin 64)) ∉ ({19,20,21,22,24,25,28,30,35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (19:(Fin 64)) ∉ ({20,21,22,24,25,28,30,35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (20:(Fin 64)) ∉ ({21,22,24,25,28,30,35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (21:(Fin 64)) ∉ ({22,24,25,28,30,35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (22:(Fin 64)) ∉ ({24,25,28,30,35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (24:(Fin 64)) ∉ ({25,28,30,35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (25:(Fin 64)) ∉ ({28,30,35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (28:(Fin 64)) ∉ ({30,35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (30:(Fin 64)) ∉ ({35,39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (35:(Fin 64)) ∉ ({39,41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (39:(Fin 64)) ∉ ({41,43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (41:(Fin 64)) ∉ ({43,44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (43:(Fin 64)) ∉ ({44,45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (44:(Fin 64)) ∉ ({45,49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (45:(Fin 64)) ∉ ({49,51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (49:(Fin 64)) ∉ ({51,53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (51:(Fin 64)) ∉ ({53,57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (53:(Fin 64)) ∉ ({57,61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (57:(Fin 64)) ∉ ({61,62} : Finset (Fin 64))), Finset.sum_insert (by decide : (61:(Fin 64)) ∉ ({62} : Finset (Fin 64))), Finset.sum_singleton]
  have unpack_fines (f:ℕ → ℤ) : (∑i ∈ ({15,17,18,19,20,21,22,23,25,26,29,31}:Finset ℕ),f i)=f 15 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 25 + (f 26 + (f 29 + (f 31))))))))))) := by
   simp only [Finset.sum_insert (by decide : (15:ℕ) ∉ ({17,18,19,20,21,22,23,25,26,29,31} : Finset ℕ)), Finset.sum_insert (by decide : (17:ℕ) ∉ ({18,19,20,21,22,23,25,26,29,31} : Finset ℕ)), Finset.sum_insert (by decide : (18:ℕ) ∉ ({19,20,21,22,23,25,26,29,31} : Finset ℕ)), Finset.sum_insert (by decide : (19:ℕ) ∉ ({20,21,22,23,25,26,29,31} : Finset ℕ)), Finset.sum_insert (by decide : (20:ℕ) ∉ ({21,22,23,25,26,29,31} : Finset ℕ)), Finset.sum_insert (by decide : (21:ℕ) ∉ ({22,23,25,26,29,31} : Finset ℕ)), Finset.sum_insert (by decide : (22:ℕ) ∉ ({23,25,26,29,31} : Finset ℕ)), Finset.sum_insert (by decide : (23:ℕ) ∉ ({25,26,29,31} : Finset ℕ)), Finset.sum_insert (by decide : (25:ℕ) ∉ ({26,29,31} : Finset ℕ)), Finset.sum_insert (by decide : (26:ℕ) ∉ ({29,31} : Finset ℕ)), Finset.sum_insert (by decide : (29:ℕ) ∉ ({31} : Finset ℕ)), Finset.sum_singleton]
  have paid:=Finset.sum_le_univ_sum_of_nonneg (s:=({14,17,19,20,21,22,24,25,28,30,35,39,41,43,44,45,49,51,53,57,61,62}:Finset (Fin 64))) nn
  rw [unpack_rows] at paid
  have deductions:=Finset.sum_le_sum_of_subset_of_nonneg (f:=centroid q)
   (show ({15,17,18,19,20,21,22,23,25,26,29,31}:Finset ℕ) ⊆ Icc 1 32 by decide) (fun d _ _=>fineNonneg q d)
  rw [unpack_fines] at deductions
  change (∑i:Fin 64,radialWeight i*radial q i)-∑d∈Icc 1 32,centroid q d ≤ _
  omega
 have origin : ∀ c:Fin 8 × Fin 8, R (seat c)=98 → ∃a b sw:Bool,seat (move a b sw c)=0 := by decide +kernel
 have orient : ∀c:Fin 8 × Fin 8,seat c ∈ ({47,55,61,62,63}:Finset (Fin 64)) →
  ∃sw:Bool,seat (move false false sw c) ∈ ({47,55,63}:Finset (Fin 64)) := by decide +kernel
 have keep0 : ∀(sw:Bool)(c:Fin 8 × Fin 8),seat c=0 → seat (move false false sw c)=0 := by decide +kernel
 have keep63 : ∀(sw:Bool)(c:Fin 8 × Fin 8),seat c=63 → seat (move false false sw c)=63 := by decide +kernel
 have another : ∀c:Fin 8 × Fin 8,R (seat c)=98 → seat c ≠ 0 → seat c ≠ 63 →
   ∃sw:Bool,seat (move false false sw c)=7 := by decide +kernel
 have three : ∀s:Fin 64,R s=98 → s ≠ 0 → s=7 ∨ s=56 ∨ s=63 := by decide +kernel
 change registered g ≤ 550468
 by_contra no
 have hi:550468 < registered g := by omega
 let q0:=flat g inj
 have hi0 : 550468 < funds q0 := hi.trans_eq (authentic g inj)
 have c60:R (q0 59)=98 := by
  by_contra h
  have b:=stage0 q0 h
  omega
 obtain ⟨a,b,t,z60⟩:=origin (g 59) c60
 let h:Fin 64 → Fin 8 × Fin 8 := fun i=>move a b t (g i)
 have hj:Function.Injective h := (move a b t).injective.comp inj
 let q:=flat h hj
 have h60:q 59=0 := z60
 have eq1:registered h=registered g := same a b t g
 have hi1:550468 < funds q := (hi.trans_eq eq1.symm).trans_eq (authentic h hj)
 have good:q 29 ∈ ({47,55,61,62,63}:Finset (Fin 64)) := by
  by_contra hh
  have b0:=stage1 q h60 hh
  omega
 obtain ⟨sw,z30⟩:=orient (h 29) good
 let k:Fin 64 → Fin 8 × Fin 8 := fun i=>move false false sw (h i)
 have kj:Function.Injective k := (move false false sw).injective.comp hj
 let rr:=flat k kj
 have p60:rr 59=0 := keep0 sw _ h60
 have eq2:registered k=registered h := same false false sw h
 have hi2:550468 < funds rr := ((hi.trans_eq eq1.symm).trans_eq eq2.symm).trans_eq (authentic k kj)
 have pc:rr 29=47 ∨ rr 29=55 ∨ rr 29=63 := by
  have mm:rr 29∈({47,55,63}:Finset (Fin 64)) := z30
  simpa only [Finset.mem_insert,Finset.mem_singleton] using mm
 rcases pc with far|edge|opp
 · have b0:=stage2 rr p60 far
   omega
 · have c48:R (rr 47)=98 := by
    by_contra hh
    have b0:=stage3 rr p60 edge hh
    omega
   have nz:rr 47 ≠ 0 := fun ee=>(by decide : (47:Fin 64) ≠ 59) (rr.injective (ee.trans p60.symm))
   have end8 : funds rr ≤ 550468 := second rr p60 edge (three _ c48 nz)
   omega
 · have c48:R (rr 47)=98 := by
    by_contra hh
    have b0:=stage4 rr p60 opp hh
    omega
   have nz:rr 47 ≠ 0 := fun ee=>(by decide : (47:Fin 64) ≠ 59) (rr.injective (ee.trans p60.symm))
   have nl:rr 47 ≠ 63 := fun ee=>(by decide : (47:Fin 64) ≠ 29) (rr.injective (ee.trans opp.symm))
   obtain ⟨sw3,z48⟩:=another (k 47) c48 nz nl
   let f:Fin 64 → Fin 8 × Fin 8 := fun i=>move false false sw3 (k i)
   have fj:Function.Injective f := (move false false sw3).injective.comp kj
   let r3:=flat f fj
   have p0:r3 59=0 := keep0 sw3 _ p60
   have p3:r3 29=63 := keep63 sw3 _ opp
   have p4:r3 47=7 := z48
   have eq3:registered f=registered k := same false false sw3 k
   have hi3:550468 < funds r3 := (((hi.trans_eq eq1.symm).trans_eq eq2.symm).trans_eq eq3.symm).trans_eq (authentic f fj)
   have end8:funds r3 ≤ 550468 := first r3 p0 p3 p4
   omega
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1
