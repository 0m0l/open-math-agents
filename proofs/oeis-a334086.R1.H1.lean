import OMAReductions.R_oeis_a334086_R1

-- Step oeis-a334086.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A334086
-- Source: https://oeis.org/A334086/b334086.txt
/-!
# The 216 exceptions through 4592329

This implements the finite sumset test suggested by the parent reduction.
Store 2i and 2i+1 in separate masks at position i. An odd translation
exchanges the masks and contributes one carry to the even result.
One triangular index can be capped at 2149 by symmetry. No assumptions
about the supplied exception list are made. Two kernel equalities check
all the bits, including the absent ones. The tail remains open.
-/

namespace A334086Finite

open OMA.S_oeis_a334086

private def T (i : ℕ) := i*(i+1)/2

private def collect (v : List ℕ) (f : ℕ → ℕ) :=
  v.foldl (fun a x => a ||| f x) 0

private def encode (v : List ℕ) (r : ℕ) :=
  collect v fun z => if z%2=r then (1 <<< (z/2)) else 0

private def tri (r : ℕ) := encode ((List.range 3031).map T) r

private def pair (r : ℕ) := collect ((List.range 2150).map T) fun y =>
  if y%2=0 then tri r <<< (y/2) else tri (1-r) <<< ((y+1-r)/2)

private def cover (r : ℕ) := collect (List.range 39) fun x => pair r <<< (x^4)

private def gaps : List ℕ := [
    19,82,109,118,145,149,271,280,296,349,350,371,392,
    454,491,643,670,692,754,755,923,937,986,989,1021,1031,
    1150,1189,1210,1294,1346,1372,1610,1682,1699,1720,1819,1913,2050,
    2065,2141,2227,2479,2524,2753,2996,3184,3451,3590,3805,3968,4129,
    4139,4199,4261,4706,5185,5327,6124,6286,6637,6664,7117,7294,7510,
    7604,7615,7699,7784,7861,8023,8182,8330,8644,9019,9058,9310,9655,
    9826,10036,10135,10255,10810,10871,10897,10960,11017,11200,11395,11401,11602,
    11830,12094,13039,13309,13909,14072,15953,16100,16405,17164,17339,18433,18725,
    22696,22777,23368,23896,24535,25387,25429,25846,25930,26110,26221,27208,28237,
    28714,31100,31219,31516,33040,33202,34264,34669,35587,35989,36622,37093,37099,
    37657,37750,37912,38089,38761,39487,43612,44540,44648,51652,53857,55162,55516,
    58043,65317,66337,68371,70294,74821,75115,78910,79690,80563,81473,86479,87541,
    89077,90097,91195,93562,96187,98182,104345,107212,110494,113314,114911,119842,126559,
    135655,143612,146869,155119,155833,163690,165172,173299,199537,203590,208234,234527,234799,
    235426,250651,253393,259258,264679,275467,277027,284914,285565,364924,375874,381040,386581,
    458842,478771,490189,492022,508018,531739,577345,592531,645259,661099,740131,825439,902965,
    1149925,1268722,1444732,2300473,3064159,3177019,3372266,4592329]

private theorem read_union (v : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (collect v f).testBit i = true ↔ ∃ x ∈ v, (f x).testBit i = true := by
  have aux (l : List ℕ) (a : ℕ) :
      (l.foldl (fun b x => b ||| f x) a).testBit i = true ↔
        a.testBit i = true ∨ ∃ x ∈ l, (f x).testBit i = true := by
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true]
      simp only [List.mem_cons]
      grind
  simpa [collect] using aux v 0

private theorem read_encode (v : List ℕ) {r : ℕ} (hr : r < 2) (i : ℕ) :
    (encode v r).testBit i = true ↔ 2*i+r ∈ v := by
  have bit (j : ℕ) : ((1:ℕ) <<< j).testBit i = true ↔ j = i := by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
  rw [encode,read_union]
  constructor
  · rintro ⟨z,hz,h⟩
    split at h
    · rw [bit] at h
      rwa [show 2*i+r = z by omega]
    · simp at h
  · intro h
    exact ⟨2*i+r,h,by rw [if_pos (by omega), bit]; omega⟩

private theorem read_tri {r : ℕ} (hr : r < 2) (i : ℕ) :
    (tri r).testBit i = true ↔ ∃ z < 3031, T z = 2*i+r := by
  rw [tri,read_encode _ hr,List.mem_map]
  simp only [List.mem_range]

private theorem read_translate {r : ℕ} (hr : r < 2) (y i : ℕ) :
    (if y%2=0 then tri r <<< (y/2) else tri (1-r) <<< ((y+1-r)/2)).testBit i = true ↔
    ∃ z < 3031, y+T z = 2*i+r := by
  split
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,read_tri hr]
    constructor
    · rintro ⟨h,z,l,e⟩
      exact ⟨z,l,by omega⟩
    · rintro ⟨z,l,e⟩
      exact ⟨by omega,z,l,by omega⟩
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,read_tri (r:=1-r) (by omega)]
    constructor
    · rintro ⟨h,z,l,e⟩
      exact ⟨z,l,by omega⟩
    · rintro ⟨z,l,e⟩
      exact ⟨by omega,z,l,by omega⟩

private theorem read_pair {r : ℕ} (hr : r < 2) (i : ℕ) :
    (pair r).testBit i = true ↔ ∃ y < 2150, ∃ z < 3031, T y+T z = 2*i+r := by
  rw [pair,read_union]
  simp only [List.mem_map, List.mem_range, read_translate hr]
  grind

private theorem read_cover {r : ℕ} (hr : r < 2) (i : ℕ) :
    (cover r).testBit i = true ↔
      ∃ x < 39, ∃ y < 2150, ∃ z < 3031, 2*x^4+T y+T z = 2*i+r := by
  rw [cover,read_union]
  simp only [List.mem_range,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,read_pair hr]
  constructor
  · rintro ⟨x,hx,h,y,hy,z,hz,e⟩
    exact ⟨x,hx,y,hy,z,hz,by omega⟩
  · rintro ⟨x,hx,y,hy,z,hz,e⟩
    exact ⟨x,hx,by omega,y,hy,z,hz,by omega⟩

private theorem monotoneT : Monotone T :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))

private theorem bounds {x y z : ℕ} (h : 2*x^4+T y+T z ≤ 4592329) (hy : y ≤ z) :
    x < 39 ∧ y < 2150 ∧ z < 3031 := by
  refine ⟨?_,?_,?_⟩
  · by_contra! big
    have := Nat.pow_le_pow_left big 4
    omega
  · by_contra! big
    have := monotoneT big
    have := monotoneT hy
    have : T 2150 = 2312325 := by decide
    omega
  · by_contra! big
    have := monotoneT big
    have : T 3031 = 4594996 := by decide
    omega

private theorem member {r : ℕ} (hr : r < 2) {i : ℕ} (hi : i < 2296165) :
    (cover r).testBit i = true ↔ Rep (2*i+r) := by
  rw [read_cover hr]
  constructor
  · rintro ⟨x,_,y,_,z,_,h⟩
    exact ⟨x,y,z,h.symm⟩
  · rintro ⟨x,y,z,e⟩
    change 2*i+r = 2*x^4+T y+T z at e
    rcases le_total y z with h|h
    · obtain ⟨a,b,c⟩ := bounds (x:=x) (by omega) h
      exact ⟨x,a,y,b,z,c,e.symm⟩
    · obtain ⟨a,b,c⟩ := bounds (x:=x) (by omega) h
      exact ⟨x,a,z,b,y,c,by omega⟩

private def mask := ((1:ℕ) <<< 2296165)-1

private theorem mask_bit {n i : ℕ} (hi : i < n) :
    (((1:ℕ) <<< n)-1).testBit i = true := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hi

private theorem exceptions {r : ℕ} (hr : r < 2) (i : ℕ) (hi : i < 2296165)
    (h : cover r &&& mask = mask ^^^ encode gaps r) :
    ¬ Rep (2*i+r) ↔ 2*i+r ∈ gaps := by
  have yes : mask.testBit i = true := mask_bit hi
  have e := congrArg (fun n : ℕ => n.testBit i) h
  simp only [Nat.testBit_and,Nat.testBit_xor,yes,Bool.and_true,Bool.true_xor] at e
  rw [← member hr hi, ← read_encode gaps hr, e]
  simp

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem even_lane : cover 0 &&& mask = mask ^^^ encode gaps 0 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem odd_lane : cover 1 &&& mask = mask ^^^ encode gaps 1 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem count_exceptions : OMA.R_oeis_a334086_R1.H1 := by
  have bounded : ∀ n ∈ gaps, 0 < n ∧ n ≤ 4592329 := by decide +kernel
  have hits (r : ℕ) (hr : r < 2) : cover r &&& mask = mask ^^^ encode gaps r := by
    rcases (by omega : r=0 ∨ r=1) with rfl|rfl
    · exact even_lane
    · exact odd_lane
  have equality : {n : ℕ | 0 < n ∧ n ≤ 4592329 ∧ ¬ Rep n} = (gaps.toFinset : Set ℕ) := by
    ext n
    change (0 < n ∧ n ≤ 4592329 ∧ ¬ Rep n) ↔ n ∈ gaps.toFinset
    rw [List.mem_toFinset]
    have equiv (h : n ≤ 4592329) : ¬ Rep n ↔ n ∈ gaps := by
      have hr := Nat.mod_lt n (by decide : 0 < 2)
      have e := exceptions hr (n/2) (by omega) (hits _ hr)
      rwa [Nat.div_add_mod] at e
    exact ⟨fun h => (equiv h.2.1).mp h.2.2,
      fun h => ⟨(bounded _ h).1,(bounded _ h).2,(equiv (bounded _ h).2).mpr h⟩⟩
  unfold OMA.R_oeis_a334086_R1.H1
  rw [equality,Set.ncard_coe_finset,List.toFinset_card_of_nodup (by decide +kernel : gaps.Nodup)]
  rfl

end A334086Finite

theorem OMA.solution : OMA.R_oeis_a334086_R1.H1 := A334086Finite.count_exceptions
