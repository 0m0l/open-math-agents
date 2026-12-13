import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.List.Forall2

-- Credit: @dashu-code
namespace E470Base

def bits : List Nat → Nat
| [] => 1
| d :: ds => let v := bits ds; v ||| (v <<< d)

def Reps (xs : List Nat) (x : Nat) := ∃ w : List Nat, w.Sublist xs ∧ w.sum = x

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem sound (xs : List Nat) (n : Nat) (h : (bits xs).testBit n = true) : Reps xs n := by
  induction xs generalizing n with
  | nil =>
    have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp (show (1 : Nat).testBit n = true from h)
    exact ⟨[], .slnil, by simp [hz]⟩
  | cons d ds ih =>
    simp only [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hd,h⟩
    · obtain ⟨w,hw,e⟩ := ih n h
      exact ⟨w,.cons d hw,e⟩
    · obtain ⟨w,hw,e⟩ := ih (n-d) h
      exact ⟨d::w,.cons_cons d hw,by simp only [List.sum_cons,e]; omega⟩

def Cover (xs : List Nat) (L U : Nat) := ∀ n, L ≤ n → n ≤ U → Reps xs n

def base : List Nat := [1,3,5,13,15,19,23,39,47,57,65,69,95,115,141,195]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem baseCover : Cover base 50 700 := by
  intro n hl hu
  apply sound
  have cert : ((bits base >>> 50) % 2^651) = 2^651-1 := by decide
  have hk : n-50 < 651 := by omega
  have he : 50+(n-50) = n := by omega
  have h := congrArg (fun x : Nat => x.testBit (n-50)) cert
  change (((bits base >>> 50) % 2^651).testBit (n-50)) = (2^651-1).testBit (n-50) at h
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,decide_eq_true hk,Bool.true_and,he] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem extend {xs : List Nat} {L U d : Nat} (prev : Cover xs L U) (h : L+d ≤ U+1) : Cover (d::xs) L (U+d) := by
  intro n hl hu
  by_cases low : n ≤ U
  · obtain ⟨w, hw, e⟩ := prev n hl low
    exact ⟨w,.cons d hw,e⟩
  · obtain ⟨w, hw, e⟩ := prev (n-d) (by omega) (by omega)
    exact ⟨d::w,.cons_cons d hw,by simp only [List.sum_cons,e]; omega⟩
def pool : List Nat := [210795,174135,102695,85215,70265,61617,58045,42159,34827,28405,20539,17043,16215,14053,13395,11609,9165,6555,5681,5405,4485,4465,3705,3243,3055,2679,2185,1833,1495,1311,1235,1081,897,893,741,705,611,437,345,299,285,247,235] ++ base
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem poolSpec : pool.Nodup ∧ (∀ d ∈ pool, 0 < d ∧ d < 4005105 ∧ d ∣ 4005105) := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem million : Cover pool 50 1000000 := by
  have h0 := baseCover
  have h1 := extend (d := 235) h0 (by decide)
  have h2 := extend (d := 247) h1 (by decide)
  have h3 := extend (d := 285) h2 (by decide)
  have h4 := extend (d := 299) h3 (by decide)
  have h5 := extend (d := 345) h4 (by decide)
  have h6 := extend (d := 437) h5 (by decide)
  have h7 := extend (d := 611) h6 (by decide)
  have h8 := extend (d := 705) h7 (by decide)
  have h9 := extend (d := 741) h8 (by decide)
  have h10 := extend (d := 893) h9 (by decide)
  have h11 := extend (d := 897) h10 (by decide)
  have h12 := extend (d := 1081) h11 (by decide)
  have h13 := extend (d := 1235) h12 (by decide)
  have h14 := extend (d := 1311) h13 (by decide)
  have h15 := extend (d := 1495) h14 (by decide)
  have h16 := extend (d := 1833) h15 (by decide)
  have h17 := extend (d := 2185) h16 (by decide)
  have h18 := extend (d := 2679) h17 (by decide)
  have h19 := extend (d := 3055) h18 (by decide)
  have h20 := extend (d := 3243) h19 (by decide)
  have h21 := extend (d := 3705) h20 (by decide)
  have h22 := extend (d := 4465) h21 (by decide)
  have h23 := extend (d := 4485) h22 (by decide)
  have h24 := extend (d := 5405) h23 (by decide)
  have h25 := extend (d := 5681) h24 (by decide)
  have h26 := extend (d := 6555) h25 (by decide)
  have h27 := extend (d := 9165) h26 (by decide)
  have h28 := extend (d := 11609) h27 (by decide)
  have h29 := extend (d := 13395) h28 (by decide)
  have h30 := extend (d := 14053) h29 (by decide)
  have h31 := extend (d := 16215) h30 (by decide)
  have h32 := extend (d := 17043) h31 (by decide)
  have h33 := extend (d := 20539) h32 (by decide)
  have h34 := extend (d := 28405) h33 (by decide)
  have h35 := extend (d := 34827) h34 (by decide)
  have h36 := extend (d := 42159) h35 (by decide)
  have h37 := extend (d := 58045) h36 (by decide)
  have h38 := extend (d := 61617) h37 (by decide)
  have h39 := extend (d := 70265) h38 (by decide)
  have h40 := extend (d := 85215) h39 (by decide)
  have h41 := extend (d := 102695) h40 (by decide)
  have h42 := extend (d := 174135) h41 (by decide)
  have h43 := extend (d := 210795) h42 (by decide)
  intro n hl hu
  exact h43 n hl (Nat.le_trans hu (by decide))
end E470Base


namespace E470Residual
abbrev Row := Prod Nat (Prod Nat Nat)
def rows : List Row := [(67,71,6547189693),(67,71,26761637821),(67,71,46976085949),(67,73,3629479955),(67,73,24405440531),(67,73,45181401107),(67,79,2728341029),(67,79,25188838949),(67,83,4301687689),(67,83,27885210505),(67,89,8857097059),(67,89,34125157219),(67,97,14662156619),(67,101,20230316431),(67,107,4816697089),(67,109,19698548279),(67,127,13334170901),(67,139,3812848289),(67,167,4115026333),(67,179,10897276009),(67,193,5879455019),(67,239,8795902789),(67,269,5466614359),(71,73,7108561087),(71,73,29106636991),(71,79,8547970393),(71,79,32329674073),(71,83,13594350797),(71,83,38565139661),(71,89,1575295823),(71,89,28329712463),(71,97,3737734615),(71,97,32870321623),(71,101,26659135403),(71,107,23914024229),(71,109,21249790963),(71,127,5467047433),(71,131,5699502077),(71,149,14946616283),(71,163,20330488861),(71,193,1983288631),(71,199,14328218833),(71,239,11482417913),(73,79,12793209911),(73,79,37235516471),(73,83,17963312131),(73,89,19388775841),(73,97,14621021081),(73,101,16086896389),(73,107,18799776043),(73,109,10028957501),(73,131,16503024595),(73,139,16326923531),(73,163,3058878899),(73,179,5338929571),(73,193,5527880249),(73,239,4842332311),(73,251,4508577691),(79,83,14570791861),(79,89,19778859847),(79,97,4506504719),(79,101,19822764163),(79,109,20937566987),(79,139,11428501997),(79,173,10656384331),(79,223,7413905201),(83,89,6075230291),(83,97,6882787003),(83,101,16046357567),(83,107,11237583185),(83,109,13646830951),(83,157,15946986967),(83,191,13464151781),(83,211,12812527321),(83,257,11609614811),(83,277,10716285487),(89,97,27777220489),(89,101,13005596213),(89,107,8796569339),(89,139,1831195867),(89,157,13772450749),(89,173,4615853741),(89,251,5615279723),(89,277,7285553029),(97,107,16501938211),(97,109,5122233989),(97,157,7148807381),(97,191,4541636767),(101,131,15953354831),(101,167,9034276043),(101,263,6044037611),(107,157,4980909919),(107,173,10123725743),(107,211,5324964817),(109,173,2121188761),(109,199,6120954227),(109,239,7224828907),(127,239,7355592049),(131,149,1179635903),(139,149,10753456087),(157,179,3239811319),(193,223,4539375839),(193,239,3484774351)]
def exceptions : List (Prod Row Nat) := []
def couldExtend (c : Row) (w : Nat) : Bool := decide (c.2.1 < w) && decide (w^4 <= c.2.2) && decide (c.2.2 % w = 0) && decide ((2*4005105*c.1*c.2.1*c.2.2+30) % (8*7741440*(c.1+1)*(c.2.1+1)*(w+1)) = 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checked : rows.all (fun c => (List.range 512).all fun w => !couldExtend c w || exceptions.contains (c,w)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem fourthRootBound : rows.all (fun c => decide (c.2.2 < 512^4)) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem listed {c : Row} {w : Nat} (hc : c ∈ rows) (hw : w < 512) (h : couldExtend c w = true) : (c,w) ∈ exceptions := by
  have row := List.all_eq_true.mp checked c hc
  have hit := List.all_eq_true.mp row w (List.mem_range.mpr hw)
  simpa [h] using hit
end E470Residual


namespace E470Cert
def ps : List Nat := [67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397]
def A (u v : Nat) := 8010210*u*v
def B (u v : Nat) := 123863040*(u+1)*(v+1)
def top (u v : Nat) := 999999999999999999999 / (4005105*u*v)
def G (u v : Nat) := Nat.gcd (B u v) (A u v)
def step (u v : Nat) := B u v / G u v
def bez : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (0,0)
  | n+1, a, b => if b == 0 then (1,0) else let e := bez n b (a%b); (e.2, e.1 - ((a/b : Nat) : Int)*e.2)
def seed (u v : Nat) :=
  let g := G u v
  let m := step u v
  let f := (bez 80 (A u v / g) m).1
  ((-((30 / g : Nat) : Int)*f) % (m : Int)).toNat
def active (u v : Nat) : Bool := decide (u<v) && decide (v^4 ≤ top u v) && (30 % G u v == 0)
def valid (u v : Nat) : Bool := !active u v || (decide (0 < B u v) && decide (seed u v < step u v) && ((A u v * seed u v + 30) % B u v == 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem checked : ps.all (fun u => ps.all (valid u)) = true := by decide +kernel

def vals (u v : Nat) := if active u v then (((List.range (top u v / step u v + 1)).map (fun j => seed u v + step u v*j)).filter (fun t => decide (v^4 ≤ t ∧ t ≤ top u v))) else []
def rows := ps.flatMap fun u => ps.flatMap fun v => (vals u v).map fun t => (u,v,t)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem count : rows.length = 103 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem covers {u v t : Nat} (pu : u ∈ ps) (pv : v ∈ ps) (uv : u<v) (lo : v^4 ≤ t) (hi : t ≤ top u v) (hit : B u v ∣ A u v*t+30) : (u,v,t) ∈ rows := by
  have gd : G u v ∣ 30 := (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right (B u v) (A u v)) t)).mpr ((Nat.gcd_dvd_left (B u v) (A u v)).trans hit)
  have ac : active u v = true := by simp [active, uv, Nat.le_trans lo hi, Nat.mod_eq_zero_of_dvd gd]
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked u pu) v pv
  have h : (0 < B u v ∧ seed u v < step u v) ∧ (A u v * seed u v + 30) % B u v = 0 := by simpa [valid,ac] using ok
  have cong := (Nat.ModEq.add_right_cancel' 30 ((Nat.modEq_zero_iff_dvd.mpr hit).trans (show A u v * seed u v + 30 ≡ 0 [MOD B u v] from h.2).symm)).cancel_left_div_gcd h.1.1
  change t % step u v = seed u v % step u v at cong
  rw [Nat.mod_eq_of_lt h.1.2] at cong
  have eq := Nat.mod_add_div t (step u v)
  rw [cong] at eq
  have ht : t ∈ vals u v := by
    simp only [vals,ac,if_true,List.mem_filter,List.mem_map,decide_eq_true_eq]
    exact ⟨⟨t / step u v, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi)), eq⟩, lo, hi⟩
  exact List.mem_flatMap.mpr ⟨u,pu,List.mem_flatMap.mpr ⟨v,pv,List.mem_map.mpr ⟨t,ht,rfl⟩⟩⟩
end E470Cert

namespace E470Bridge

def ps : List Nat := [67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem tab : (List.range 400).all (fun k => !(decide (67 ≤ k ∧ k.Prime)) || ps.contains k) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem memP {n : Nat} (p : n.Prime) (lo : 67 ≤ n) (hi : n < 400) : n ∈ ps := by
  have f := List.all_eq_true.mp tab n (List.mem_range.mpr hi)
  simpa [lo,p] using f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem four {a b c d e : Nat} (ab : a ≤ b) (ac : a ≤ c) (ad : a ≤ d) (ae : a ≤ e) : a^4 ≤ b*c*d*e := by
  calc a^4 = a*a*a*a := by ring
       _ ≤ b*c*d*e := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ab ac) ad) ae
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem evenSucc {p : Nat} (prime : p.Prime) (large : 2 < p) : ∃ j, p+1=2*j := by
  obtain ⟨j,h⟩ := prime.odd_of_ne_two (by omega)
  exact ⟨j+1, by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem toSieve (u v w x y z : Nat) (pu : u.Prime) (pv : v.Prime) (pw : w.Prime) (px : x.Prime) (py : y.Prime) (pz : z.Prime)
    (hu : 67 ≤ u) (uv : u<v) (vw : v<w) (wx : w<x) (xy : x<y) (yz : y<z)
    (hn : 4005105*u*v*(w*x*y*z) < 1000000000000000000000)
    (he : 7741440*(u+1)*(v+1)*(w+1)*(x+1)*(y+1)*(z+1) = 8010210*u*v*(w*x*y*z)+30) :
    let t := w*x*y*z
    u ∈ ps ∧ v ∈ ps ∧ v^4 ≤ t ∧ t ≤ 999999999999999999999 / (4005105*u*v) ∧
    123863040*(u+1)*(v+1) ∣ 8010210*u*v*t+30 ∧ w < 512 ∧ w^4 ≤ t ∧ t%w=0 ∧
    61931520*(u+1)*(v+1)*(w+1) ∣ 8010210*u*v*t+30 := by
  dsimp only
  have uvpos : 0 < u := by omega
  have vvpos : 0 < v := by omega
  have H (a b : Nat) (h1 : a ≤ v) (h2 : b ≤ w) := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4005105 hu) h1)
    (four (b:=w) (c:=x) (d:=y) (e:=z) h2 (by omega) (by omega) (by omega))
  have hvlt : v < 400 := by
    by_contra! hh
    exact (Nat.not_lt_of_ge ((show 1000000000000000000000 ≤ 4005105*67*400*400^4 by decide).trans (H 400 400 hh (by omega)))) hn
  have hwlt : w < 512 := by
    by_contra! hh
    exact (Nat.not_lt_of_ge ((show 1000000000000000000000 ≤ 4005105*67*67*512^4 by decide).trans (H 67 512 (by omega) hh))) hn
  have hi : w*x*y*z ≤ 999999999999999999999 / (4005105*u*v) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [Nat.mul_comm]; omega
  obtain ⟨j,ej⟩ := evenSucc pw (by omega)
  obtain ⟨k,ek⟩ := evenSucc px (by omega)
  obtain ⟨l,el⟩ := evenSucc py (by omega)
  obtain ⟨m,em⟩ := evenSucc pz (by omega)
  refine ⟨memP pu hu (by omega), memP pv (by omega) hvlt, four (by omega) (by omega) (by omega) (by omega),hi,?_,hwlt,four (by omega) (by omega) (by omega) (by omega),?_,?_⟩
  · refine ⟨j*k*l*m,?_⟩; rw [←he,ej,ek,el,em]; ring
  · apply Nat.mod_eq_zero_of_dvd; exact ⟨x*y*z,by ring⟩
  · refine ⟨k*l*m,?_⟩; rw [←he,ek,el,em]; ring

end E470Bridge

namespace E470Radical
open scoped BigOperators
private theorem expand {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg (fun j _ => h j)
    nlinarith only [ih, mul_nonneg (h i) hs, mul_le_mul_of_nonneg_left ih (h i)]

theorem smallRadical (q : Fin 6 → ℕ) (hq : ∀ i, 67 ≤ q i)
    (bound : 4005105 * (∏ i, q i) * 67 < 10^21) :
    2*4005105*(∏ i, q i) < 7741440*(∏ i, (q i+1)) := by
  have hp : ∏ i, q i ≤ 125^6 := by omega
  have hreal : (∏ i, (q i : ℝ)) ≤ (125 : ℝ)^6 := by exact_mod_cast hp
  have pos (i : Fin 6) : (0:ℝ) < q i := by exact_mod_cast (show 0 < q i by have := hq i; omega)
  have pp : 0 < ∏ i, (q i : ℝ) := Finset.prod_pos (fun i _ => pos i)
  let z := fun i : Fin 6 => (125 : ℝ) / q i
  have zp : 1 ≤ ∏ i, z i := by
    simp only [z, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (one_le_div pp).2 hreal
  have amgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin 6)) (fun _ => (1:ℝ)) z (by simp) (by simp) (by intro i _; exact le_of_lt (div_pos (by norm_num) (pos i)))
  have am : (∏ i, z i)^((6:ℝ)⁻¹) ≤ (∑ i, z i)/6 := by simpa using amgm
  have lower := (Real.one_le_rpow zp (by norm_num : (0 : ℝ) ≤ (6:ℝ)⁻¹)).trans am
  have sz : (∑ i, z i) = 125 * ∑ i, (q i : ℝ)⁻¹ := by simp [z,div_eq_mul_inv,Finset.mul_sum]
  rw [sz] at lower
  have prodBound := expand Finset.univ (fun i : Fin 6 => (q i : ℝ)⁻¹) (fun i => le_of_lt (inv_pos.mpr (pos i)))
  have fac : (∏ i, (1 + (q i : ℝ)⁻¹)) = (∏ i, ((q i : ℝ)+1))/(∏ i, (q i : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp [(pos i).ne'] <;> ring
  rw [fac] at prodBound
  have ratio : (2*4005105:ℝ)/7741440 < (∏ i, ((q i : ℝ)+1))/(∏ i,(q i : ℝ)) := by linarith only [lower,prodBound]
  have out := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<7741440) pp).1 ratio
  rw [mul_comm _ (7741440:ℝ)] at out
  exact_mod_cast out
end E470Radical

namespace E470DivisorLink
open ArithmeticFunction

theorem sigmaList (xs : List ℕ) (nd : xs.Nodup) (pr : ∀ p ∈ xs, Nat.Prime p) :
    sigma 1 xs.prod = (xs.map (fun p => p+1)).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have hp := pr p (by simp)
    have hxs : ∀ q ∈ xs, Nat.Prime q := fun q hq => pr q (List.mem_cons_of_mem _ hq)
    have cop : Nat.Coprime p xs.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hxs q hq)).mpr (fun eq => fresh (eq ▸ hq))
    rw [List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime cop, ih tail hxs, sigma_one_apply p]
    simp [hp.sum_divisors]

theorem radicalNotProper {n : ℕ} (xs : List ℕ) (nd : xs.Nodup) (pr : ∀ p ∈ xs, Nat.Prime p)
    (divides : xs.prod ∣ n) (allDef : ∀ d ∈ n.properDivisors, Nat.Deficient d)
    (hab : 2*xs.prod < (xs.map (fun p => p+1)).prod) : ¬xs.prod < n := by
  intro lt
  have deficient := allDef xs.prod (Nat.mem_properDivisors.mpr ⟨divides,lt⟩)
  change (∑ i ∈ xs.prod.properDivisors, i) < xs.prod at deficient
  have e := sigmaList xs nd pr
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at e
  omega

theorem excessWitness {n e : ℕ} (h : sigma 1 n = 2*n+e)
    (s : Finset ℕ) (hs : s ⊆ n.properDivisors) (he : ∑ i ∈ s, i = e) : ¬Nat.Weird n := by
  intro hw
  have hn : 0 < n := Nat.pos_of_ne_zero (fun hz => Nat.not_weird_zero (hz ▸ hw))
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have diff := Finset.sum_sdiff (f := fun x : ℕ => x) hs
  exact hw.2 ⟨hn,n.properDivisors \ s,Finset.sdiff_subset,by omega⟩

end E470DivisorLink

namespace E470Exponents
open ArithmeticFunction
private def base : List ℕ := [3,5,13,19,23,47]
private theorem sigmaList (xs : List ℕ) (nd : xs.Nodup) (pr : ∀ p ∈ xs, Nat.Prime p) :
    sigma 1 xs.prod = (xs.map (fun p => p+1)).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have hp := pr p (by simp)
    have hxs : ∀ q ∈ xs, Nat.Prime q := fun q hq => pr q (List.mem_cons_of_mem _ hq)
    have cop : Nat.Coprime p xs.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hxs q hq)).mpr (fun eq => fresh (eq ▸ hq))
    rw [List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime cop, ih tail hxs, sigma_one_apply p]
    simp [hp.sum_divisors]
theorem forceOne (q e : Fin 6 → ℕ) (hq : ∀ i, 67 ≤ q i) (prime : ∀ i, (q i).Prime)
    (he : ∀ i, 0 < e i) (nd : (base ++ List.ofFn q).Nodup)
    (hn : 4005105*(∏ i, (q i)^(e i)) < 10^21)
    (hd : ∀ d ∈ (4005105*(∏ i, (q i)^(e i))).properDivisors, Nat.Deficient d)
    (meanBound : 4005105*(∏ i, q i)*67 < 10^21 → 2*4005105*(∏ i, q i) < 7741440*(∏ i, (q i+1))) :
    ∀ i, e i = 1 := by
  let r := 4005105*(∏ i, q i)
  let k := ∏ i, (q i)^(e i-1)
  have split : 4005105*(∏ i, (q i)^(e i)) = r*k := by
    dsimp [r,k]; rw [Nat.mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    calc (q i)^(e i) = (q i)^((e i-1)+1) := by rw [Nat.sub_add_cancel (he i)]
         _ = q i*(q i)^(e i-1) := by rw [pow_succ, Nat.mul_comm]
  rw [split] at hn hd
  have ppos (j : Fin 6) : 0 < q j := (prime j).pos
  have kp : 0 < k := Finset.prod_pos (fun j _ => pow_pos (ppos j) _)
  have rp : 0 < r := Nat.mul_pos (by decide) (Finset.prod_pos (fun j _ => ppos j))
  have fixedPrime : ∀ p ∈ base, Nat.Prime p := by decide
  have sig := sigmaList (base ++ List.ofFn q) nd (by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact fixedPrime p h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      exact prime j)
  have bs : base.prod = 4005105 := by decide
  have bss : (base.map (fun p => p+1)).prod = 7741440 := by decide
  have sigR : sigma 1 r = 7741440*(∏ i, (q i+1)) := by
    simpa only [r, List.map_append, List.prod_append, bs, bss, List.map_ofFn, Fin.prod_ofFn, Function.comp_apply] using sig
  intro i
  by_contra ne
  have tk : q i^(e i-1) ∣ k := Finset.dvd_prod_of_mem (fun j : Fin 6 => (q j)^(e j-1)) (Finset.mem_univ i)
  have pi : q i ≤ q i^(e i-1) := by
    calc q i = q i^1 := (pow_one _).symm
         _ ≤ q i^(e i-1) := Nat.pow_le_pow_right (ppos i) (by have := he i; omega)
  have hk := (hq i).trans (pi.trans (Nat.le_of_dvd kp tk))
  have defic := hd r (Nat.mem_properDivisors.mpr ⟨⟨k,rfl⟩, by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < k by omega) rp⟩)
  change (∑ j ∈ r.properDivisors, j) < r at defic
  have ab := meanBound (lt_of_le_of_lt (Nat.mul_le_mul_left r hk) hn)
  rw [Nat.mul_assoc 2 4005105] at ab
  change 2*r < _ at ab
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at sigR
  omega
end E470Exponents
namespace E470Joined
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem rows_eq : E470Cert.rows = E470Residual.rows := by decide +kernel
end E470Joined

namespace E470Joined
/-- The excess 30 branch has no squarefree six-prime extension under the size cap. -/
theorem noThirty (u v w x y z : Nat) (pu : u.Prime) (pv : v.Prime)
    (pw : w.Prime) (px : x.Prime) (py : y.Prime) (pz : z.Prime)
    (hu : 67 ≤ u) (uv : u < v) (vw : v < w) (wx : w < x) (xy : x < y) (yz : y < z)
    (hn : 4005105*u*v*(w*x*y*z) < 1000000000000000000000) :
    7741440*(u+1)*(v+1)*(w+1)*(x+1)*(y+1)*(z+1) ≠ 8010210*u*v*(w*x*y*z)+30 := by
  intro eqn
  obtain ⟨ua,va,lo,hi,hit,wlt,wlo,wd,ext⟩ := E470Bridge.toSieve u v w x y z pu pv pw px py pz hu uv vw wx xy yz hn eqn
  let t := w*x*y*z
  have mem : (u,v,t) ∈ E470Cert.rows := E470Cert.covers ua va uv lo hi hit
  rw [rows_eq] at mem
  have good : E470Residual.couldExtend (u,v,t) w = true := by
    have mod0 : (2*4005105*u*v*t+30) % (8*7741440*(u+1)*(v+1)*(w+1)) = 0 := Nat.mod_eq_zero_of_dvd ext
    change w^4 ≤ t at wlo
    change t % w = 0 at wd
    simp only [E470Residual.couldExtend, decide_eq_true vw, decide_eq_true wlo, decide_eq_true wd, decide_eq_true mod0, Bool.true_and]
  have bad := E470Residual.listed mem wlt good
  exact List.not_mem_nil bad
end E470Joined

namespace E470Pool

def Good (xs : List ℕ) (D : ℕ) : Prop := xs.Nodup ∧ ∀ d ∈ xs, 0 < d ∧ d < D ∧ d ∣ D

theorem extend {xs : List ℕ} {D q : ℕ} (good : Good xs D) (pos : 0 < q) (fresh : ¬q ∣ D) :
    Good (xs ++ xs.map (q * ·)) (q*D) := by
  obtain ⟨nd, spec⟩ := good
  have dis : xs.Disjoint (xs.map (q * ·)) := by
    intro d hd hm
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact fresh ((Nat.dvd_mul_right q a).trans (spec _ hd).2.2)
  refine ⟨List.nodup_append'.mpr ⟨nd,List.Nodup.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left pos h) nd,dis⟩, ?_⟩
  intro d hd
  rcases List.mem_append.mp hd with old | new
  · obtain ⟨dp,lt,dvd⟩ := spec d old
    exact ⟨dp,lt.trans_le (by simpa using Nat.mul_le_mul_right D pos),dvd.trans (Nat.dvd_mul_left D q)⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp new
    obtain ⟨ap,lt,dvd⟩ := spec a ha
    exact ⟨Nat.mul_pos pos ap,Nat.mul_lt_mul_of_pos_left lt pos,Nat.mul_dvd_mul_left q dvd⟩

theorem realize {xs : List ℕ} {n e : ℕ} (g : Good xs n) (h : ∃ w : List ℕ, w.Sublist xs ∧ w.sum = e) :
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ ∑ i ∈ s, i = e := by
  obtain ⟨w,sub,eqn⟩ := h
  have nw : w.Nodup := g.1.sublist sub
  refine ⟨w.toFinset, ?_, ?_⟩
  · intro d hd
    have sd := g.2 d (sub.subset (List.mem_toFinset.mp hd))
    exact Nat.mem_properDivisors.mpr ⟨sd.2.2,sd.2.1⟩
  · rw [← eqn]
    clear sub eqn
    induction w with
    | nil => simp
    | cons a t ih =>
      obtain ⟨na,nt⟩ := List.nodup_cons.mp nw
      simp [na, ih nt]
end E470Pool
namespace E470Bounds

theorem factor_bound (xs : List Nat) (h : ∀ q ∈ xs, 67 ≤ q) :
    67^xs.length * (xs.map (·+1)).prod ≤ 68^xs.length * xs.prod := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    have hq := h q (by simp)
    have hqs := ih (fun x hx => h x (List.mem_cons_of_mem q hx))
    have one : 67*(q+1) ≤ 68*q := by omega
    have H := Nat.mul_le_mul one hqs
    simpa only [List.length_cons,List.map_cons,List.prod_cons,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H

theorem bound (xs : List Nat) (len : xs.length = 6) (h : ∀ q ∈ xs, 67 ≤ q) :
    7741440 * (xs.map (·+1)).prod - 8010210*xs.prod ≤ 1000000*(xs.map (·+1)).prod := by
  have p := factor_bound xs h
  rw [len] at p
  have a : (67:Nat)^6 = 90458382169 := by decide
  have b : (68:Nat)^6 = 98867482624 := by decide
  rw [a,b] at p
  omega

theorem low {p q : Nat} (h : 8010210*q < 7741440*p) (lt : 7741440*p-8010210*q < 50) :
    7741440*p = 8010210*q+30 := by omega
end E470Bounds
namespace E470Base
theorem scaleAppend {xs : List Nat} {q L U : Nat} (cov : Cover xs L U)
    (qp : 0 < q) (overlap : L + q*L ≤ U+1) (step : L + q ≤ U+1) :
    Cover (xs ++ xs.map (q * ·)) L (U+q*U) := by
  intro n hl hu
  by_cases low : n ≤ U
  · obtain ⟨a,ha,sa⟩ := cov n hl low
    exact ⟨a,ha.trans (List.sublist_append_left ..),sa⟩
  · let k := (n-L)/q
    have divEq : (n-L)%q + q*k = n-L := Nat.mod_add_div ..
    have rem := Nat.mod_lt (n-L) qp
    have lower : L ≤ k := (Nat.le_div_iff_mul_le qp).mpr (by rw [Nat.mul_comm]; omega)
    let b := min k U
    have lu : L ≤ U := by omega
    have lb : L ≤ b := Nat.le_min.mpr ⟨lower, lu⟩
    have ub : b ≤ U := Nat.min_le_right ..
    have decomp : ∃ a, L ≤ a ∧ a ≤ U ∧ n = a+q*b := by
      by_cases fits : k ≤ U
      · have hb : b = k := Nat.min_eq_left fits
        exact ⟨L + (n-L)%q, by omega, by omega, by rw [hb]; omega⟩
      · have hb : b = U := Nat.min_eq_right (by omega)
        have prod := Nat.mul_le_mul_left q (show U ≤ k by omega)
        exact ⟨n-q*U, by omega, by omega, by rw [hb]; omega⟩
    obtain ⟨a,la,ua,e⟩ := decomp
    obtain ⟨s,hs,es⟩ := cov a la ua
    obtain ⟨t,ht,et⟩ := cov b lb ub
    refine ⟨s ++ t.map (q * ·), hs.append (ht.map _), ?_⟩
    have sumScale (ys : List Nat) : (ys.map (q * ·)).sum = q * ys.sum := by
      induction ys with
      | nil => simp
      | cons h t ih => simp [Nat.mul_add,ih]
    simpa only [List.sum_append,sumScale,es,et] using e.symm
end E470Base
namespace E470Assemble
open E470Base E470Pool

private theorem many {D U : ℕ} (qs : List ℕ) (s : List ℕ) (g : Good s D) (c : Cover s 50 U)
    (ub : 68000000 ≤ U) (nd : qs.Nodup) (pr : ∀ q ∈ qs, Nat.Prime q)
    (small : ∀ q ∈ qs, q ≤ 200000) (fresh : ∀ q ∈ qs, ¬q ∣ D) :
    ∃ t : List ℕ, Good t (D*qs.prod) ∧ Cover t 50 (U*(qs.map (·+1)).prod) := by
  induction qs generalizing D U s with
  | nil => exact ⟨s, by simpa using g, by simpa using c⟩
  | cons q qs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have pq := pr q (by simp)
    have sm := small q (by simp)
    have f := fresh q (by simp)
    have s' := E470Pool.extend g pq.pos f
    have c' := scaleAppend c pq.pos (by omega) (by omega)
    obtain ⟨t,gt,ct⟩ := ih _ s' c' (by omega) ht
      (fun r hr => pr r (by simp [hr])) (fun r hr => small r (by simp [hr])) (by
        intro r hr dvd
        have pp := pr r (by simp [hr])
        rcases pp.dvd_mul.mp dvd with h | h
        · exact hn ((Nat.prime_dvd_prime_iff_eq pp pq).mp h ▸ hr)
        · exact fresh r (by simp [hr]) h)
    refine ⟨t, ?_, ?_⟩
    · simpa only [List.prod_cons,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using gt
    · rw [show U+q*U = U*(q+1) by ring] at ct
      simpa only [List.map_cons,List.prod_cons,Nat.mul_assoc] using ct

private theorem prodLower (qs : List ℕ) (r : ℕ) (big : ∀ q ∈ qs, r ≤ q) : r^qs.length ≤ qs.prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simpa [Nat.pow_succ,Nat.mul_comm] using Nat.mul_le_mul (big q (by simp)) (ih (fun x hx => big x (by simp [hx])))

private theorem boundEach (qs : List ℕ) (big : ∀ q ∈ qs, 67 ≤ q) (q : ℕ) (hq : q ∈ qs) :
    67^(qs.length-1)*q ≤ qs.prod := by
  have p := prodLower (qs.erase q) 67 (fun a ha => big a (List.mem_of_mem_erase ha))
  rw [List.length_erase_of_mem hq] at p
  have r := Nat.mul_le_mul_left q p
  rw [List.prod_erase hq] at r
  rwa [Nat.mul_comm] at r

private theorem primeFresh {q : ℕ} (pq : q.Prime) (b : 67 ≤ q) : ¬q ∣ 4005105 := by
  intro h
  rw [show 4005105 = 3*(5*(13*(19*(23*47)))) by decide] at h
  simp only [pq.dvd_mul] at h
  rcases h with h | h | h | h | h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega

private theorem fullPool (u : ℕ) (qs : List ℕ) (len : qs.length = 5) (pu : u.Prime) (hu : 67 ≤ u)
    (pr : ∀ q ∈ qs, q.Prime) (asc : ∀ q ∈ qs, u < q) (nd : qs.Nodup)
    (hn : 4005105*((u::qs).prod) < 10^21) :
    ∃ t, Good t (4005105*((u::qs).prod)) ∧ Cover t 50 (1000000*((u::qs).map (·+1)).prod) := by
  have big : ∀ q ∈ u::qs, 67 ≤ q := by
    intro q h; rcases List.mem_cons.mp h with rfl | h
    · exact hu
    · exact Nat.le_trans hu (Nat.le_of_lt (asc _ h))
  have cap : u < 300 := by
    by_contra! h
    have bound := prodLower (u::qs) 300 (by intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact h; exact Nat.le_trans h (Nat.le_of_lt (asc _ ha)))
    rw [List.length_cons,len] at bound
    omega
  have cap2 : ∀ q ∈ qs, q ≤ 200000 := by
    intro q h
    have b := boundEach (u::qs) big q (List.mem_cons_of_mem u h)
    rw [List.length_cons,len] at b
    omega
  have f := E470Pool.extend (show Good pool 4005105 from poolSpec) pu.pos (primeFresh pu hu)
  have c := E470Base.scaleAppend million pu.pos (by omega) (by omega)
  obtain ⟨t,gt,ct⟩ := many qs _ f c (by omega) nd pr cap2 (by
    intro x hx dvd
    have px := pr x hx
    rcases px.dvd_mul.mp dvd with a | a
    · have eq := (Nat.prime_dvd_prime_iff_eq px pu).mp a
      have := asc x hx; omega
    · exact primeFresh px (big x (by simp [hx])) a)
  refine ⟨t, ?_, ?_⟩
  · simpa only [List.prod_cons,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using gt
  · rw [show 1000000 + u*1000000 = 1000000*(u+1) by ring] at ct
    simpa only [List.map_cons,List.prod_cons,Nat.mul_assoc] using ct
end E470Assemble
namespace E470Assemble
open ArithmeticFunction
abbrev base : List ℕ := [3,5,13,19,23,47]
theorem square (u v w x y z : ℕ) (pu : u.Prime) (pv : v.Prime) (pw : w.Prime)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (hu : 67 ≤ u)
    (uv : u<v) (vw : v<w) (wx : w<x) (xy : x<y) (yz : y<z)
    (hn : 4005105*[u,v,w,x,y,z].prod < 10^21) : ¬(4005105*[u,v,w,x,y,z].prod).Weird := by
  let qs := [u,v,w,x,y,z]
  let rest := [v,w,x,y,z]
  have big : ∀ a ∈ qs, 67 ≤ a := by simp [qs]; omega
  have prime : ∀ a ∈ qs, Nat.Prime a := by simpa [qs] using And.intro pu ⟨pv,pw,px,py,pz⟩
  have asc : ∀ a ∈ rest, u < a := by simp [rest]; omega
  have nd : (base ++ qs).Nodup := by simp [base,qs]; omega
  have pr : ∀ p ∈ base ++ qs, p.Prime := by
    intro p hp; rcases List.mem_append.mp hp with h | h
    · exact (show ∀ a ∈ base, Nat.Prime a by decide) p h
    · exact prime p h
  have sig := E470DivisorLink.sigmaList _ nd pr
  simp only [List.prod_append,List.map_append] at sig
  change sigma 1 (4005105*qs.prod) = 7741440*(qs.map (·+1)).prod at sig
  intro weird
  have abundance := Nat.abundant_iff_sum_divisors.mp weird.1
  rw [← sigma_one_apply, sig] at abundance
  have ab : 8010210*qs.prod < 7741440*(qs.map (·+1)).prod := by simpa only [← Nat.mul_assoc] using abundance
  let e := 7741440*(qs.map (·+1)).prod - 8010210*qs.prod
  have el : 50 ≤ e := by
    by_contra! h
    have ex := E470Bounds.low ab h
    apply E470Joined.noThirty u v w x y z pu pv pw px py pz hu uv vw wx xy yz
      (by simpa [Nat.mul_assoc] using hn)
    simpa [qs,Nat.mul_assoc] using ex
  have upper := E470Bounds.bound qs (by rfl) big
  have rp : ∀ a ∈ rest, Nat.Prime a := fun a ha => prime a (List.mem_cons_of_mem u ha)
  have rd : rest.Nodup := by simp [rest]; omega
  obtain ⟨s,gs,cs⟩ := fullPool u rest rfl pu hu rp asc rd hn
  obtain ⟨t,ht,et⟩ := E470Pool.realize gs (cs e el upper)
  apply E470DivisorLink.excessWitness (n:=4005105*qs.prod) (e:=e) ?_ t ht et weird
  rw [sig]
  dsimp only [e]
  omega
end E470Assemble
namespace E470Box
abbrev fixed := [3,5,13,19,23,47]
abbrev slot (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) := x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)
private theorem decode (ps : List ℕ) {xs : List (ℕ × ℕ)} (h : List.Forall₂ slot (ps.map fun p => (p,1,true)) xs) : xs = ps.map (fun p => (p,1)) := by
  induction ps generalizing xs with
  | nil => cases h; rfl
  | cons p ps ih =>
    cases h with
    | cons h ht =>
      exact (List.cons.injEq ..).mpr ⟨Prod.ext h.2.1.symm (h.2.2.2 rfl).symm, ih ht⟩

abbrev tailCond (ys : List (ℕ × ℕ)) (lo : ℕ) :=
  (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) lo

def Closed (lo : ℕ) := ∀ xs ys : List (ℕ × ℕ),
    (List.Forall₂ slot (fixed.map fun p => (p,1,true)) xs ∧ tailCond ys lo ∧ ys.length = 6) →
    ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

theorem close (lo : ℕ) (lower : 67 ≤ lo)
    (square : ∀ (u v w x y z : ℕ), u.Prime → v.Prime → w.Prime → x.Prime → y.Prime → z.Prime →
      67 ≤ u → u < v → v < w → w < x → x < y → y < z →
      4005105*[u,v,w,x,y,z].prod < 10^21 → ¬(4005105*[u,v,w,x,y,z].prod).Weird) : Closed lo := by
  intro xs ys fit _
  dsimp only
  intro cap weird defic
  obtain ⟨fx,tc,len⟩ := fit
  rw [decode fixed fx] at cap weird defic
  obtain ⟨a,ys1,eq1,len1⟩ := List.length_eq_succ_iff.mp len
  subst ys
  obtain ⟨b,ys2,eq2,len2⟩ := List.length_eq_succ_iff.mp len1
  subst ys1
  obtain ⟨c,ys3,eq3,len3⟩ := List.length_eq_succ_iff.mp len2
  subst ys2
  obtain ⟨d,ys4,eq4,len4⟩ := List.length_eq_succ_iff.mp len3
  subst ys3
  obtain ⟨f,ys5,eq5,len5⟩ := List.length_eq_succ_iff.mp len4
  subst ys4
  obtain ⟨g,ys6,eq6,len6⟩ := List.length_eq_succ_iff.mp len5
  subst ys5
  have emp := List.length_eq_zero_iff.mp len6
  subst ys6
  simp only [tailCond,List.foldr_cons,List.foldr_nil] at tc
  rcases tc with ⟨la,_,pa,_,ea,ab,_,pb,_,eb,bc,_,pc,_,ec,cd,_,pd,_,ed,df,_,pf,_,ef,fg,_,pg,_,eg,_⟩
  let q : Fin 6 → ℕ := ![a.1,b.1,c.1,d.1,f.1,g.1]
  let e : Fin 6 → ℕ := ![a.2,b.2,c.2,d.2,f.2,g.2]
  have big : ∀ i, 67 ≤ q i := by intro i; fin_cases i <;> simp [q] <;> omega
  have prime : ∀ i, (q i).Prime := by intro i; fin_cases i <;> simp [q] <;> assumption
  have pos : ∀ i, 0 < e i := by intro i; fin_cases i <;> simp [e] <;> omega
  have nd : (fixed ++ List.ofFn q).Nodup := by
    change [3,5,13,19,23,47,a.1,b.1,c.1,d.1,f.1,g.1].Nodup
    simp; omega
  have eqN : ((fixed.map (fun p => (p,1)) ++ [a,b,c,d,f,g]).map (fun (x : ℕ × ℕ) => x.1^x.2)).prod = 4005105*∏ i, (q i)^(e i) := by
    simp [fixed,Fin.prod_univ_succ,q,e]; ring
  rw [eqN] at cap weird defic
  have ones := E470Exponents.forceOne q e big prime pos nd cap defic (E470Radical.smallRadical q big)
  have eq : 4005105*(∏ i, (q i)^(e i)) = 4005105*[a.1,b.1,c.1,d.1,f.1,g.1].prod := by
    simp [ones,Fin.prod_univ_succ,q]
  rw [eq] at cap weird
  exact square _ _ _ _ _ _ pa pb pc pd pf pg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) cap weird
end E470Box
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro _
  exact E470Box.close 67 (by decide) E470Assemble.square
