import OMAReductions.R_oeis_a066023_R1_H2_R1_H1_R1
import Mathlib


namespace LittleMimir.A066023.PhaseRecovery

/-- The cyclotomic polynomial in the coordinate m+1. -/
private def shiftedCyclo (x : ℤ) : ℤ := x^6-7*x^5+21*x^4-35*x^3+35*x^2-21*x+7

private def homogeneous (h x a b c d e f : ℤ) : ℤ :=
  a*h^5+b*h^4*x+c*h^3*x^2+d*h^2*x^3+e*h*x^4+f*x^5

private def phaseDenominator : ℕ → ℤ
  | 3 => 5461
  | 4 => 36163
  | 5 => 23622901
  | 6 => 158369
  | 7 => 39904
  | _ => 1

private def phaseInverse (k : ℕ) (h j : ℤ) : ℤ :=
  match k with
  | 3 => homogeneous h j (-16632) (-209188) (-74956) (-320852) 688156 (-641753)
  | 4 => homogeneous h j 3968 (-375942) (-488467) (-56784) 69972 (-93492)
  | 5 => homogeneous h j 29570100 (-366807784) (-488045152) (-133818517) 15250480 (-14384580)
  | 6 => homogeneous h j (-187967) 4400839 2449661 981761 (-16447) 17267
  | 7 => homogeneous h j 15015 589557 (-3306) 58986 (-13) 241
  | _ => 0

private def certificate (k : ℕ) (x : ℤ) : ℤ :=
  match k with
  | 3 => ([-39933432, -132912157, -199069311, -204065792, -161611310, -101048486, -49090160, -17969084, -4492271, -641753] : List ℤ).foldr (fun a r => a+x*r) 0
  | 4 => ([9527168, -58245859, -222373417, -328255116, -321657168, -251298264, -179371164, -119195244, -72672096, -39764676, -19143516, -7853328, -2617776, -654444, -93492] : List ℤ).foldr (fun a r => a+x*r) 0
  | 5 => ([70997810100, 156274844999, 113835484497, -84878721004, -255432790802, -296369139710, -231711222932, -144305254604, -91047908371, -64373406853, -48066236400, -34028227380, -21680460620, -12544078400, -6538922600, -3020761800, -1208304720, -402768240, -100692060, -14384580] : List ℤ).foldr (fun a r => a+x*r) 0
  | 6 => ([-451308767, -1734170270, -2945966975, -2423593410, 142129596, 2565723006, 3546245101, 3093320118, 1948220106, 900473441, 333603858, 139297788, 114328025, 119411334, 104427526, 74937464, 48387451, 28807002, 15839579, 7977354, 3626070, 1450428, 483476, 120869, 17267] : List ℤ).foldr (fun a r => a+x*r) 0
  | 7 => ([36051015, 12343541, -143224452, -311135986, -263721038, 47414948, 342036856, 461068832, 410584720, 275076396, 136628562, 39484102, -8856260, -21357924, -15998206, -6606670, -84084, 2366994, 2389926, 1787324, 1178352, 719712, 413224, 222684, 111342, 50610, 20244, 6748, 1687, 241] : List ℤ).foldr (fun a r => a+x*r) 0
  | _ => 0

set_option maxHeartbeats 1200000 in
private theorem certificate_identity (k : ℕ) (x : ℤ) (hk : 3≤k) (hkTop : k≤7) :
    phaseInverse k 7 (x^k)-7^5*phaseDenominator k*x=shiftedCyclo x*certificate k x := by
  interval_cases k <;> simp only [phaseInverse,phaseDenominator,homogeneous,certificate,
    shiftedCyclo,List.foldr_cons,List.foldr_nil] <;> ring

private theorem homogeneous_modEq {u x y : ℤ} (hxy : x ≡ y [ZMOD u]) (h a b c d e f : ℤ) :
    homogeneous h x a b c d e f ≡ homogeneous h y a b c d e f [ZMOD u] := by
  unfold homogeneous
  exact (((((Int.ModEq.rfl.add (hxy.mul_left (b*h^4))).add
    ((hxy.pow 2).mul_left (c*h^3))).add ((hxy.pow 3).mul_left (d*h^2))).add
    ((hxy.pow 4).mul_left (e*h))).add ((hxy.pow 5).mul_left f))

private theorem inverse_modEq {k : ℕ} {u x y : ℤ}
    (hk : 3≤k) (hkTop : k≤7) (hxy : x ≡ y [ZMOD u]) (h : ℤ) :
    phaseInverse k h x ≡ phaseInverse k h y [ZMOD u] := by
  interval_cases k <;> exact homogeneous_modEq hxy _ _ _ _ _ _ _

private theorem inverse_scale {k : ℕ} (hk : 3≤k) (hkTop : k≤7) (j : ℤ) :
    phaseInverse k 7 (7*j)=7^5*phaseInverse k 1 j := by
  interval_cases k <;> simp only [phaseInverse,homogeneous] <;> ring

/-- For support sizes three through seven, the signed cofactor phase gives an
explicit linear congruence in the actual cyclotomic coordinate. -/
private theorem phase_recovery {k : ℕ} {u x j : ℤ} (hk : 3≤k) (hkTop : k≤7)
    (h7 : IsCoprime u (7:ℤ)) (hr : u∣shiftedCyclo x) (hp : x^k ≡ 7*j [ZMOD u]) :
    phaseDenominator k*x ≡ phaseInverse k 1 j [ZMOD u] := by
  have hLift : (7:ℤ)^5*(phaseDenominator k*x) ≡ phaseInverse k 7 (x^k) [ZMOD u] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show (7:ℤ)^5*(phaseDenominator k*x)=7^5*phaseDenominator k*x by ring,
      certificate_identity k x hk hkTop]
    exact dvd_mul_of_dvd_left hr _
  have hScale := hLift.trans (inverse_modEq hk hkTop hp 7)
  rw [inverse_scale hk hkTop] at hScale
  apply Int.modEq_iff_dvd.mpr
  apply (h7.pow_right (n:=5)).dvd_of_dvd_mul_left
  have hd := Int.modEq_iff_dvd.mp hScale
  rwa [←mul_sub] at hd

private theorem recovery_difference {k : ℕ} {u x y j : ℤ} (hk : 3≤k) (hkTop : k≤7)
    (h7 : IsCoprime u (7:ℤ)) (hx : u∣shiftedCyclo x) (hy : u∣shiftedCyclo y)
    (hpx : x^k ≡ 7*j [ZMOD u]) (hpy : y^k ≡ 7*j [ZMOD u]) :
    u∣phaseDenominator k*(x-y) := by
  have he := (phase_recovery hk hkTop h7 hy hpy).trans
    (phase_recovery hk hkTop h7 hx hpx).symm
  simpa only [mul_sub] using Int.modEq_iff_dvd.mp he

/-- The cofactor determines the actual coordinate uniquely modulo every
denominator coprime to the listed integer for its support size. -/
private theorem phase_unique {k : ℕ} {u x y j : ℤ} (hk : 3≤k) (hkTop : k≤7)
    (h7 : IsCoprime u (7:ℤ)) (hD : IsCoprime u (phaseDenominator k))
    (hx : u∣shiftedCyclo x) (hy : u∣shiftedCyclo y)
    (hpx : x^k ≡ 7*j [ZMOD u]) (hpy : y^k ≡ 7*j [ZMOD u]) :
    x ≡ y [ZMOD u] := by
  apply Int.modEq_iff_dvd.mpr
  rw [←neg_sub, dvd_neg]
  exact hD.dvd_of_dvd_mul_left (recovery_difference hk hkTop h7 hx hy hpx hpy)

private def diffSeventh (a b : ℤ) : ℤ :=
  a^6+a^5*b+a^4*b^2+a^3*b^3+a^2*b^4+a*b^5+b^6

private theorem root_power {u x : ℤ} (hx : u∣shiftedCyclo x) :
    u∣(x-1)^7+1 := by
  rw [show (x-1)^7+1=x*shiftedCyclo x by unfold shiftedCyclo; ring]
  exact dvd_mul_of_dvd_right hx _

private theorem root_lift {a : ℕ} {p x y : ℤ} (ha : 0<a) (h7 : IsCoprime p (7:ℤ))
    (hx : p^a∣shiftedCyclo x) (hy : p^a∣shiftedCyclo y) (hDiff : p∣x-y) :
    p^a∣x-y := by
  let X := x-1
  let Y := y-1
  have hxp : p∣X^7+1 := (dvd_pow (dvd_refl p) ha.ne').trans (root_power hx)
  obtain ⟨s,hs⟩ := hxp
  have hX : IsCoprime p X := ⟨s,-X^6,by linear_combination -hs⟩
  let Q := diffSeventh X Y
  let R := 6*X^5+5*X^4*Y+4*X^3*Y^2+3*X^2*Y^3+2*X*Y^4+Y^5
  obtain ⟨r,hr⟩ := hDiff
  have hQr : 7*X^6-Q=p*r*R := by
    dsimp [Q,R,X,Y]
    unfold diffSeventh
    linear_combination R*hr
  obtain ⟨s',t,ht⟩ := h7.mul_right (hX.pow_right (n:=6))
  have hQ : IsCoprime p Q := ⟨s'+t*r*R,t,by linear_combination ht-t*hQr⟩
  have hPow := dvd_sub (root_power hx) (root_power hy)
  have hEq : (x-1)^7+1-((y-1)^7+1)=(x-y)*Q := by
    dsimp [Q,X,Y]
    unfold diffSeventh
    ring
  rw [hEq] at hPow
  exact (hQ.pow_left (m:=a)).dvd_of_dvd_mul_right hPow

/-- At a prime power, a collision can occur only if the whole prime power
divides the inverse denominator. A collision modulo a prime cannot persist
through unique lifts past that denominator's exponent. -/
private theorem phase_unique_prime_power {k a : ℕ} {p x y j : ℤ} (hk : 3≤k) (hkTop : k≤7)
    (ha : 0<a) (hp : Prime p) (h7 : IsCoprime p (7:ℤ))
    (hD : ¬ p^a∣phaseDenominator k)
    (hx : p^a∣shiftedCyclo x) (hy : p^a∣shiftedCyclo y)
    (hpx : x^k ≡ 7*j [ZMOD p^a]) (hpy : y^k ≡ 7*j [ZMOD p^a]) :
    p^a∣x-y := by
  by_cases hDiff : p∣x-y
  · exact root_lift ha h7 hx hy hDiff
  · have hScaled := recovery_difference hk hkTop (h7.pow_left (m:=a)) hx hy hpx hpy
    have hC := (hp.coprime_iff_not_dvd.mpr hDiff)
    exact (hD ((hC.pow_left (m:=a)).dvd_of_dvd_mul_right hScaled)).elim

private def collisionTable (p a b : ℕ) : Prop :=
  ∀ x y : Fin p, shiftedCyclo (x.val:ℤ) % p=0 →
    shiftedCyclo (y.val:ℤ) % p=0 → (x.val:ℤ)^3 % p=(y.val:ℤ)^3 % p →
    x=y ∨ (x.val=a ∧ y.val=b) ∨ (x.val=b ∧ y.val=a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem collision43 : collisionTable 43 9 23 := by
  unfold collisionTable
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem collision127 : collisionTable 127 96 112 := by
  unfold collisionTable
  decide +kernel

private theorem shiftedCyclo_modEq {p x y : ℤ} (h : x ≡ y [ZMOD p]) :
    shiftedCyclo x ≡ shiftedCyclo y [ZMOD p] := by
  unfold shiftedCyclo
  exact ((((((h.pow 6).sub ((h.pow 5).mul_left 7)).add ((h.pow 4).mul_left 21)).sub
    ((h.pow 3).mul_left 35)).add ((h.pow 2).mul_left 35)).sub (h.mul_left 21)).add Int.ModEq.rfl

private theorem fixed_collision {p a b : ℕ} (hp : 0<p) (hTable : collisionTable p a b)
    {x y j : ℤ} (hx : (p:ℤ)∣shiftedCyclo x) (hy : (p:ℤ)∣shiftedCyclo y)
    (hpx : x^3 ≡ 7*j [ZMOD (p:ℤ)]) (hpy : y^3 ≡ 7*j [ZMOD (p:ℤ)]) :
    (x ≡ y [ZMOD (p:ℤ)]) ∨
      ((x ≡ (a:ℤ) [ZMOD (p:ℤ)]) ∧ (y ≡ (b:ℤ) [ZMOD (p:ℤ)])) ∨
      ((x ≡ (b:ℤ) [ZMOD (p:ℤ)]) ∧ (y ≡ (a:ℤ) [ZMOD (p:ℤ)])) := by
  have hpZ : 0<(p:ℤ) := by exact_mod_cast hp
  have hx0 := Int.emod_nonneg x hpZ.ne'
  have hy0 := Int.emod_nonneg y hpZ.ne'
  have hxUp := Int.emod_lt_of_pos x hpZ
  have hyUp := Int.emod_lt_of_pos y hpZ
  let X : Fin p := ⟨(x % p).toNat,by omega⟩
  let Y : Fin p := ⟨(y % p).toNat,by omega⟩
  have hxCast : (X.val:ℤ)=x%p := Int.toNat_of_nonneg hx0
  have hyCast : (Y.val:ℤ)=y%p := Int.toNat_of_nonneg hy0
  have hxm : x ≡ (X.val:ℤ) [ZMOD (p:ℤ)] := by rw [hxCast]; exact (Int.mod_modEq x (p:ℤ)).symm
  have hym : y ≡ (Y.val:ℤ) [ZMOD (p:ℤ)] := by rw [hyCast]; exact (Int.mod_modEq y (p:ℤ)).symm
  have hX := (shiftedCyclo_modEq hxm).dvd_iff.mp hx
  have hY := (shiftedCyclo_modEq hym).dvd_iff.mp hy
  have hP : (X.val:ℤ)^3 ≡ (Y.val:ℤ)^3 [ZMOD (p:ℤ)] :=
    ((hxm.pow 3).symm.trans (hpx.trans hpy.symm)).trans (hym.pow 3)
  rcases hTable X Y (Int.emod_eq_zero_of_dvd hX) (Int.emod_eq_zero_of_dvd hY) hP with
    hEq|⟨ha,hb⟩|⟨hb,ha⟩
  · rw [hEq] at hxm
    exact Or.inl (hxm.trans hym.symm)
  · rw [ha] at hxm
    rw [hb] at hym
    exact Or.inr (Or.inl ⟨hxm,hym⟩)
  · rw [hb] at hxm
    rw [ha] at hym
    exact Or.inr (Or.inr ⟨hxm,hym⟩)

private theorem exceptional_residue {p x j r a : ℤ}
    (h7 : IsCoprime p (7:ℤ)) (h : x ≡ a [ZMOD p])
    (hpow : x^3 ≡ 7*j [ZMOD p]) (hconst : a^3 ≡ 7*r [ZMOD p]) :
    j ≡ r [ZMOD p] := by
  have hAll := (hpow.symm.trans (h.pow 3)).trans hconst
  apply Int.modEq_iff_dvd.mpr
  apply h7.dvd_of_dvd_mul_left
  have hd := Int.modEq_iff_dvd.mp hAll
  rwa [←mul_sub] at hd

/-- The only distinct triple phases modulo 43 are the pair 9, 23. -/
private theorem triple_collision_43 {x y j : ℤ} (hx : (43:ℤ)∣shiftedCyclo x) (hy : (43:ℤ)∣shiftedCyclo y)
    (hpx : x^3 ≡ 7*j [ZMOD 43]) (hpy : y^3 ≡ 7*j [ZMOD 43]) :
    (x ≡ y [ZMOD 43]) ∨ ((j ≡ 12 [ZMOD 43]) ∧
      (((x ≡ 9 [ZMOD 43]) ∧ (y ≡ 23 [ZMOD 43])) ∨
        ((x ≡ 23 [ZMOD 43]) ∧ (y ≡ 9 [ZMOD 43])))) := by
  have h7 : IsCoprime (43:ℤ) 7 := ⟨-6,37,by norm_num⟩
  rcases fixed_collision (by decide) collision43 hx hy hpx hpy with h|h|h
  · exact Or.inl h
  · exact Or.inr ⟨exceptional_residue h7 h.1 hpx (by decide),Or.inl h⟩
  · exact Or.inr ⟨exceptional_residue h7 h.1 hpx (by decide),Or.inr h⟩

/-- The only distinct triple phases modulo 127 are the pair 96, 112. -/
private theorem triple_collision_127 {x y j : ℤ} (hx : (127:ℤ)∣shiftedCyclo x) (hy : (127:ℤ)∣shiftedCyclo y)
    (hpx : x^3 ≡ 7*j [ZMOD 127]) (hpy : y^3 ≡ 7*j [ZMOD 127]) :
    (x ≡ y [ZMOD 127]) ∨ ((j ≡ 44 [ZMOD 127]) ∧
      (((x ≡ 96 [ZMOD 127]) ∧ (y ≡ 112 [ZMOD 127])) ∨
        ((x ≡ 112 [ZMOD 127]) ∧ (y ≡ 96 [ZMOD 127])))) := by
  have h7 : IsCoprime (127:ℤ) 7 := ⟨1,-18,by norm_num⟩
  rcases fixed_collision (by decide) collision127 hx hy hpx hpy with h|h|h
  · exact Or.inl h
  · exact Or.inr ⟨exceptional_residue h7 h.1 hpx (by decide),Or.inl h⟩
  · exact Or.inr ⟨exceptional_residue h7 h.1 hpx (by decide),Or.inr h⟩

private def fourthLookup841 : ℤ → ℕ
  | 107 => 64
  | 832 => 197
  | 567 => 237
  | 545 => 268
  | 227 => 271
  | 252 => 652
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem fourth841_table : ∀ x : Fin 841, shiftedCyclo (x.val:ℤ) % 841=0 →
    x.val=fourthLookup841 ((x.val:ℤ)^4 % 841) := by
  decide +kernel

/-- Even the exceptional fourth-power collision at 29 disappears modulo 29². -/
private theorem fourth_unique_841 {x y j : ℤ} (hx : (841:ℤ)∣shiftedCyclo x) (hy : (841:ℤ)∣shiftedCyclo y)
    (hpx : x^4 ≡ 7*j [ZMOD 841]) (hpy : y^4 ≡ 7*j [ZMOD 841]) : x ≡ y [ZMOD 841] := by
  have hx0 := Int.emod_nonneg x (by decide : (841:ℤ)≠0)
  have hy0 := Int.emod_nonneg y (by decide : (841:ℤ)≠0)
  have hxUp := Int.emod_lt_of_pos x (by decide : (0:ℤ)<841)
  have hyUp := Int.emod_lt_of_pos y (by decide : (0:ℤ)<841)
  let X : Fin 841 := ⟨(x % 841).toNat,by omega⟩
  let Y : Fin 841 := ⟨(y % 841).toNat,by omega⟩
  have hxCast : (X.val:ℤ)=x%841 := Int.toNat_of_nonneg hx0
  have hyCast : (Y.val:ℤ)=y%841 := Int.toNat_of_nonneg hy0
  have hxm : x ≡ (X.val:ℤ) [ZMOD 841] := by rw [hxCast]; exact (Int.mod_modEq x 841).symm
  have hym : y ≡ (Y.val:ℤ) [ZMOD 841] := by rw [hyCast]; exact (Int.mod_modEq y 841).symm
  have hX := (shiftedCyclo_modEq hxm).dvd_iff.mp hx
  have hY := (shiftedCyclo_modEq hym).dvd_iff.mp hy
  have hP : (X.val:ℤ)^4 % 841=(Y.val:ℤ)^4 % 841 :=
    ((hxm.pow 4).symm.trans (hpx.trans hpy.symm)).trans (hym.pow 4)
  have hXv := fourth841_table X (Int.emod_eq_zero_of_dvd hX)
  have hYv := fourth841_table Y (Int.emod_eq_zero_of_dvd hY)
  have hEq : X.val=Y.val := by rw [hXv,hYv,hP]
  rw [hEq] at hxm
  exact hxm.trans hym.symm

end LittleMimir.A066023.PhaseRecovery


open scoped BigOperators

namespace OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H2_R1

open LittleMimir.A066023.PhaseRecovery

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def witness (n u v : ℤ) (i : Fin 7) : ℤ :=
  ![v,v-u,v+(n-1)*u,(n^2-n+1)*u-v,(n^3-n^2+n-1)*u+v,n^2*v-(n-1)*u,n*v-u] i

private def orientation (i : Fin 7) : ℤ := if i.val=3 ∨ i.val=6 then -1 else 1

private def supportNorm (k : ℕ) (j : ℤ) : ℤ :=
  match k with
  | 1 => 16807*j^6-16807*j^5+7203*j^4-1715*j^3+245*j^2-21*j+1
  | 2 => 2401*j^6-2401*j^5+1029*j^4-245*j^3+49*j^2+7*j+1
  | 3 => 343*j^6-343*j^5+147*j^4+49*j^3+119*j^2+21*j+1
  | 4 => 49*j^6-49*j^5+49*j^4+231*j^3+161*j^2+7*j+1
  | 5 => 7*j^6-7*j^5+63*j^4+245*j^3+175*j^2-21*j+1
  | 6 => j^6-j^5+57*j^4+139*j^3+253*j^2-29*j+1
  | 7 => j^6+245*j^4+2499*j^2+7
  | _ => 1

private def support (q : Fin 7 → ℤ) : Finset (Fin 7) :=
  Finset.univ.filter fun i => q i ≠ 1

private def chart (n m g u v c : ℤ) (q : Fin 7 → ℤ) : Prop :=
  28≤n ∧ 0<g ∧ n+1=g*u ∧ m+1=g*v ∧
  29≤u ∧ u<v ∧ v<(n^2-n+1)*u ∧
  (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ cyclo n → (p:ℤ)^e < 2*n^4) ∧
  IsCoprime u v ∧ IsCoprime u (g*cyclo n) ∧ IsCoprime (7:ℤ) (g*cyclo n) ∧
  (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p%14=1) ∧
  u∣cyclo m ∧ cyclo n∣v*cyclo m ∧
  (∀ i, 0<q i) ∧ (∀ i, q i∣witness n u v i) ∧ (∏ i, q i)=cyclo n ∧
  (∀ i k, i≠k → IsCoprime (q i) (witness n u v k)) ∧
  0<c ∧ (∏ i ∈ support q, witness n u v i)=cyclo n*c ∧ IsCoprime u c ∧
  ((g*v)^(support q).card ≡ 7*(∏ i ∈ support q, orientation i)*g^(support q).card*c [ZMOD u]) ∧
  u∣supportNorm (support q).card ((∏ i ∈ support q, orientation i)*g^(support q).card*c)

private def signedCofactor (g c : ℤ) (q : Fin 7 → ℤ) : ℤ :=
  (∏ i ∈ support q, orientation i)*g^(support q).card*c

private def phaseData (k : ℕ) (u x j : ℤ) : Prop :=
  u∣shiftedCyclo x ∧
  (phaseDenominator k*x ≡ phaseInverse k 1 j [ZMOD u]) ∧
  (IsCoprime u (phaseDenominator k) → ∀ y : ℤ, u∣shiftedCyclo y →
    (y^k ≡ 7*j [ZMOD u]) → x ≡ y [ZMOD u]) ∧
  (∀ (p : ℤ) (a : ℕ), Prime p → 0<a → p^a∣u → (¬p^a∣phaseDenominator k) →
    ∀ y : ℤ, p^a∣shiftedCyclo y → (y^k ≡ 7*j [ZMOD p^a]) → p^a∣x-y) ∧
  (k=4 → (841:ℤ)∣u → ∀ y : ℤ, (841:ℤ)∣shiftedCyclo y →
    (y^4 ≡ 7*j [ZMOD 841]) → x ≡ y [ZMOD 841])

private def tripleData (p a b r u x j : ℤ) : Prop :=
  p∣u → ∀ y : ℤ, p∣shiftedCyclo y → (y^3 ≡ 7*j [ZMOD p]) →
    (x ≡ y [ZMOD p]) ∨ ((j ≡ r [ZMOD p]) ∧
      (((x ≡ a [ZMOD p]) ∧ (y ≡ b [ZMOD p])) ∨
        ((x ≡ b [ZMOD p]) ∧ (y ≡ a [ZMOD p]))))

/-- Three witnesses yield an explicit linear residue for the true denominator
phase, with the only two collision pairs recorded modulo 43 and 127. -/
def H1 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ), chart n m g u v c q → (support q).card=3 →
    phaseData 3 u (g*v) (signedCofactor g c q) →
    tripleData 43 9 23 12 u (g*v) (signedCofactor g c q) →
    tripleData 127 96 112 44 u (g*v) (signedCofactor g c q) → False

/-- Four or more witnesses retain the exact phase and the primary-power
uniqueness criterion. -/
def H2 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ), chart n m g u v c q → 4≤(support q).card →
    phaseData (support q).card u (g*v) (signedCofactor g c q) → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H2_R1_H1_R1.H2 := by
  intro low high
  unfold OMA.R_oeis_a066023_R1_H2_R1_H1_R1.H2
  intro n m g u v c q hChart hk
  change chart n m g u v c q at hChart
  change 3≤(support q).card at hk
  have hChart' := hChart
  rcases hChart' with ⟨_,_,_,hM,_,_,_,_,_,_,_,hPr,huF,_,_,_,_,_,_,_,_,hPow,_⟩
  have h7 : IsCoprime u (7:ℤ) := by
    have hPrime : Prime (7:ℤ) := by norm_num
    refine (hPrime.coprime_iff_not_dvd.mpr ?_).symm
    intro hD
    have hBad := hPr 7 (by decide) (by simpa using hD)
    norm_num at hBad
  let k := (support q).card
  let j := signedCofactor g c q
  have hkTop : k≤7 := by simpa using Finset.card_le_univ (support q)
  have hShift : shiftedCyclo (g*v)=cyclo m := by
    rw [←show g*v-1=m by omega]
    unfold shiftedCyclo cyclo
    ring
  have hRoot : u∣shiftedCyclo (g*v) := hShift ▸ huF
  have hP : (g*v)^k ≡ 7*j [ZMOD u] := by
    simpa only [k,j,signedCofactor,mul_assoc] using hPow
  have hData : phaseData k u (g*v) j := by
    refine ⟨hRoot,phase_recovery hk hkTop h7 hRoot hP,?_,?_,?_⟩
    · intro hD y hy hpy
      exact phase_unique hk hkTop h7 hD hRoot hy hP hpy
    · intro p a hPrime ha hpu hD y hy hpy
      have hpu' : p∣u := (dvd_pow (dvd_refl p) ha.ne').trans hpu
      obtain ⟨z,hz⟩ := hpu'
      obtain ⟨s,t,ht⟩ := h7
      have hp7 : IsCoprime p (7:ℤ) := ⟨z*s,t,by linear_combination ht-s*hz⟩
      exact phase_unique_prime_power hk hkTop ha hPrime hp7 hD
        (hpu.trans hRoot) hy (hP.of_dvd hpu) hpy
    · intro h4 hp y hy hpy
      have hP4 : (g*v)^4 ≡ 7*j [ZMOD 841] := (h4 ▸ hP).of_dvd hp
      exact fourth_unique_841 (hp.trans hRoot) hy hP4 hpy
  by_cases h3 : k=3
  · have hP3 : (g*v)^3 ≡ 7*j [ZMOD u] := h3 ▸ hP
    exact low n m g u v c q hChart h3 (h3 ▸ hData)
      (fun hp _ hy hpy => triple_collision_43 (hp.trans hRoot) hy (hP3.of_dvd hp) hpy)
      (fun hp _ hy hpy => triple_collision_127 (hp.trans hRoot) hy (hP3.of_dvd hp) hpy)
  · exact high n m g u v c q hChart (by omega : 4≤k) hData

end OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H2_R1
