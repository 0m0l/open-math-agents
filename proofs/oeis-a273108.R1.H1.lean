import OMAReductions.R_oeis_a273108_R1

/-!
# Pythagorean four-square representations through 10000
Credit: @Oceanswave

Each label encodes a triple x ≤ y > z and certifies that (x+y,4z) has an
integral hypotenuse. Translating the squares by x²+y²+z² produces exactly the
four-square sums for this triple and the selected fourth coordinates.
Distinct labels give distinct ordered quadruples.
-/
namespace PythagoreanSquares
open OMA.S_oeis_a273108
abbrev Tuple := ℕ × ℕ × ℕ × ℕ
def reps (n : ℕ) : Set Tuple := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

lemma finite_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic ((n,n,n,n) : Tuple)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,_,he⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  dsimp at he
  have bound (a : ℕ) : a ≤ a^2 := Nat.le_self_pow (by decide) _
  exact ⟨(bound x).trans (by omega),(bound y).trans (by omega),
    (bound z).trans (by omega),(bound w).trans (by omega)⟩

def positions : List ℕ → ℕ
  | [] => 0
  | k :: ks => (1 <<< k) ||| positions ks

lemma position_mem {xs : List ℕ} {n : ℕ} (h : (positions xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [positions] at h
  | cons k ks ih =>
    simp only [positions,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with ⟨_,_⟩ | ht
    · exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih ht)


def decode (i : ℕ) := (i%101,i/101%101,i/101/101)
def assemble (i w : ℕ) : Tuple := ((decode i).1,(decode i).2.1,(decode i).2.2,w)
def index (t : Tuple) := t.1+101*(t.2.1+101*t.2.2.1)
lemma recover (i w : ℕ) : index (assemble i w) = i := by simp [index,assemble,decode,Nat.mod_add_div]
def hypSquared (q : ℕ × ℕ × ℕ) := (q.1+q.2.1)^2 + (4*q.2.2)^2
def valid (i : ℕ) : Bool := let q := decode i
  decide (q.1 ≤ q.2.1 ∧ q.2.2 < q.2.1 ∧ hypSquared q = (hypSquared q).sqrt ^ 2)
def offset (q : ℕ × ℕ × ℕ) := q.1^2+q.2.1^2+q.2.2^2
def squares := positions ((List.range 101).map fun w => w^2)
def label (i : ℕ) := squares <<< offset (decode i)

lemma translate {i n : ℕ} (good : valid i = true) (h : (label i).testBit n = true) :
    ∃ w, assemble i w ∈ reps n := by
  obtain ⟨hxy,hzy,hs⟩ := of_decide_eq_true good
  simp only [label,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨w,_,hw⟩ := List.mem_map.mp (position_mem h.2)
  refine ⟨w,hxy,hzy,⟨(hypSquared (decode i)).sqrt,by change hypSquared (decode i) = _; simpa [pow_two] using hs⟩,?_⟩
  change offset (decode i)+w^2=n
  omega

def hits {α : Type*} (bits : α → ℕ) : List α → ℕ × ℕ
  | [] => (0,0)
  | x::xs =>
    let rest := hits bits xs
    (bits x ||| rest.1, (bits x &&& rest.1) ||| rest.2)

lemma single {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ)
    (h : (hits bits xs).1.testBit n = true) : ∃ x ∈ xs, (bits x).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    simp only [hits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hx|ht
    · exact ⟨x,List.mem_cons_self,hx⟩
    · obtain ⟨y,hy,hb⟩ := ih ht
      exact ⟨y,List.mem_cons_of_mem _ hy,hb⟩

lemma double_hit {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ) (hd : xs.Nodup)
    (h : (hits bits xs).2.testBit n = true) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ (bits x).testBit n = true ∧ (bits y).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp hd
    simp only [hits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
    rcases h with ⟨hx,ht⟩|h₂
    · obtain ⟨y,hy,hb⟩ := single bits xs n ht
      exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,fun eq => fresh (eq ▸ hy),hx,hb⟩
    · obtain ⟨y,hy,z,hz,ne,by',bz⟩ := ih distinct h₂
      exact ⟨y,List.mem_cons_of_mem _ hy,z,List.mem_cons_of_mem _ hz,ne,by',bz⟩


/-- A subfamily of admissible triples sufficient for the stated range. -/
def labels : List ℕ := [
  101, 102, 202, 10404, 204, 306, 406, 408, 31108, 21008, 612, 31312, 41516,
  62116, 1018, 51920, 1014, 92924, 83032, 31008, 52020, 42016, 82932, 124432, 93236, 1523,
  1214, 1620, 1833, 1924, 114044, 185548, 155140, 2244, 43634, 714, 41616, 2142, 2438,
  2635, 20908, 814, 144956, 94357, 64251, 10504, 186248, 1418, 32638, 43034, 63838, 75152,
  1218, 2847, 4052, 62216, 72528, 93124, 146956, 41416, 53853, 3154, 20708, 816, 63038,
  84868, 42834, 309180, 55353, 4370, 2849, 1112, 3264, 712, 2951, 248164, 31212, 95357,
  309680, 20808, 62838, 114944, 45767, 5360, 1616, 1834, 54153, 157178, 311094, 910, 41816,
  155240, 85668, 93636, 310280, 2642, 135952, 54553, 3751, 41716, 187683, 249196, 230288, 918,
  4242, 4682, 86068, 4970, 96986, 812, 134852, 208180, 4254, 270404, 5474, 808, 340588,
  4157, 62424, 62624, 104740, 62524, 62016, 2536, 309494, 157195, 402504, 63438, 177268, 4270,
  4767, 72828, 4890, 5296, 62224, 289794, 361986, 404, 64038, 4992, 710, 247564, 145656,
  61916, 218601, 208504, 1116, 107906, 210004, 92824, 1212, 1420, 103940, 5789, 77803, 165664,
  278772, 360986, 109106, 114144, 206559, 188672, 32119, 290694, 5480, 6370, 1222, 52420, 279808,
  434112, 810, 52326, 217056, 188714, 56104, 5493, 610, 413618, 94957, 4448, 3557, 218484,
  77003, 342532, 916, 64338, 309894, 433512, 159306, 1224, 63938, 606, 51820, 2444, 217756,
  402604, 86868, 64238, 218401, 5999, 4788, 5189, 2239, 5656, 5809, 1414, 4365, 157995,
  465041, 7000, 109506, 1622, 42734, 353536, 7098, 185948, 84768, 126876, 341188, 4972, 158406,
  146456, 189914, 404204, 3567, 412218, 7608, 62124, 103640, 1632, 279372, 4054, 433391, 2630,
  158006, 525836, 5586, 292712, 1220, 4872, 311494, 5478, 414018, 59304, 2448, 103740, 3234,
  176668, 342032, 6292, 79703, 1118, 85168, 371696, 1120, 1516, 310694, 219184, 5696, 434741,
  93324, 83232, 32738, 309580, 228288, 147056, 5403, 5465, 7292, 52220, 1818, 85068, 157806,
  6702, 103540, 342118, 189614, 203, 2835, 186672, 125676, 288994, 310294, 260430, 31719, 185748,
  3232, 148304, 353036, 434812, 526736, 1720, 146356, 3563, 108585, 8702, 1526, 1826, 156147,
  2234, 73752, 2840, 3248, 435512, 221433, 7378, 344218, 170936, 150919, 144947, 32838, 7676,
  125248, 64776, 3658, 269504, 290194, 7604, 84032, 43434, 360883, 309980, 312294, 212004, 123726,
  1324, 1421, 104252, 2424, 4997, 250496, 291312, 77603, 394952, 1122, 52526, 309794, 5262,
  240292, 465241, 110706, 1428, 2038, 2442, 218084, 4383, 5370, 383648, 292012, 221633, 82832,
  1820, 216456, 2430, 290612, 159178, 6774, 42434, 83632, 2030, 104352, 248064, 3252, 217556,
  136352, 412918, 118728, 435112, 2224, 176368, 126076, 75652, 4262, 269704, 168064, 4876, 4988,
  5705, 557644, 191114, 344318, 8126, 31519, 2842, 105652, 248496, 414360, 6496, 78203, 1013,
  1326, 144547, 53026, 2022, 2328, 238492, 228888, 4896, 76403, 5270, 108706, 6908, 354536,
  89334, 192014, 134952, 63638, 217584, 217784, 207680, 65576, 556444, 372944, 5970, 220401, 220433,
  6314, 669834, 123832, 1630, 145047, 186448, 340088, 156760, 249696, 464020, 189514, 436137, 9000,
  2133, 165864, 247664, 278572, 207280, 340188, 187272, 3874, 4072, 362740, 414518, 7225, 9220,
  31419, 72928, 52926, 104040, 2034, 2338, 2445, 3260, 187283, 412618, 5064, 290912, 128476,
  557144, 465941, 7136, 558844, 607, 52826, 166064, 3240, 278972, 187172, 3770, 3862, 106052,
  361586, 280108, 331328, 189114, 6890, 527336, 7126, 7728, 303, 31919, 1626, 154747, 114444,
  3043, 3158, 278872, 371178, 248864, 167264, 361286, 412518, 4848, 463920, 219201, 311320, 5712,
  373296, 291712, 7591, 160795, 90234, 31112, 21317, 2027, 185648, 145147, 145447, 2848, 2850,
  166464, 3850, 156878, 309994, 248896, 228788, 290094, 4480, 4680, 158778, 332428, 6464, 6528,
  343418, 7304, 252152, 8520, 8596, 233627, 223433, 913, 1017, 72728, 124032, 124232, 155147,
  2227, 216556, 124848, 94557, 186472, 125267, 43834, 186648, 125848, 187072, 207480, 4044, 259600,
  96557, 239392, 127676, 454301, 495328, 210104, 393952, 169736, 435068, 415360, 334528, 507, 811,
  917, 62324, 1624, 154640, 93436, 63024, 1829, 124248, 124448, 2039, 134652, 42934, 134752,
  104152, 145056, 155660, 104840, 104852, 155947, 3640, 248464, 187372, 4056, 208080, 371296, 433212,
  372496, 372896, 6480, 332928, 496928, 253752]

def seeds : List ℕ := [1,3,7,15,23,135,183]
def exceptions : List ℕ := [0,39,47,95,543] ++
  (List.range 7).flatMap fun k => seeds.map fun m => 4^k*m

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
lemma certificate : labels.all valid = true ∧ labels.Nodup ∧
    ((hits label labels).1 ||| 1) % (1 <<< 10001) = (1 <<< 10001)-1 ∧
    ((hits label labels).2 ||| positions exceptions) % (1 <<< 10001) = (1 <<< 10001)-1 := by
  decide +kernel
lemma extract {b n size : ℕ} (hn : n < size) (h : b % (1 <<< size) = (1 <<< size)-1) :
    b.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at h
  have v := congrArg (fun t => Nat.testBit t n) h
  simpa [hn] using v


end PythagoreanSquares

open PythagoreanSquares in
theorem OMA.solution : OMA.R_oeis_a273108_R1.H1 := by
  intro n hn hu
  have small : n < 10001 := by omega
  obtain ⟨valids,hd,c₁,c₂⟩ := certificate
  have good := List.all_eq_true.mp valids
  have h₁ := extract small c₁
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero,hn.ne'] at h₁
  obtain ⟨i,hi,hb⟩ := single _ _ n h₁
  obtain ⟨w,hw⟩ := translate (good i hi) hb
  refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨_,hw⟩,?_⟩
  intro unique
  have h₂ := extract small c₂
  rw [Nat.testBit_or,Bool.or_eq_true] at h₂
  rcases h₂ with many | exceptional
  · obtain ⟨i,hi,j,hj,ne,bi,bj⟩ := double_hit _ _ n hd many
    obtain ⟨u,hu'⟩ := translate (good i hi) bi
    obtain ⟨v,hv'⟩ := translate (good j hj) bj
    have distinct : assemble i u ≠ assemble j v := fun eq => ne (by simpa only [recover] using congrArg index eq)
    have bound := (Set.one_lt_ncard (finite_reps n)).mpr ⟨_,hu',_,hv',distinct⟩
    exact False.elim ((Nat.ne_of_gt bound) unique)
  · have h := position_mem exceptional
    rcases List.mem_append.mp h with singles | families
    · exact Or.inl (by simpa [hn.ne'] using singles)
    · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp families
      obtain ⟨m,hm,eq⟩ := List.mem_map.mp hk
      exact Or.inr ⟨k,m,by simpa [seeds] using hm,eq.symm⟩
