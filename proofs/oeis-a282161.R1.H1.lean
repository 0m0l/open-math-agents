import OMAReductions.R_oeis_a282161_R1

/-!
# Four squares with a prescribed square and an integral hypotenuse
Credit: @Oceanswave

For each listed (x,y,z), the kernel checks witnesses for x being a square and
for (12x)²+(5y−10z)² being an integer square. Shifting the positive squares
by x²+y²+z² gives the represented values for this triple.
-/
namespace SquarePair
open OMA.S_oeis_a282161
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
def hypSquared (q : ℕ × ℕ × ℕ) : ℤ :=
  (12 * (q.1 : ℤ))^2 + (5 * (q.2.1 : ℤ) - 10 * (q.2.2 : ℤ))^2
def valid (i : ℕ) : Bool := let q := decode i
  decide (q.1 = q.1.sqrt^2 ∧ hypSquared q = ((hypSquared q).natAbs.sqrt : ℤ)^2)
def offset (q : ℕ × ℕ × ℕ) := q.1^2+q.2.1^2+q.2.2^2
def squares := positions ((List.range 100).map fun j => (j+1)^2)
def label (i : ℕ) := squares <<< offset (decode i)

lemma translate {i n : ℕ} (good : valid i = true) (h : (label i).testBit n = true) :
    ∃ w, assemble i w ∈ reps n := by
  obtain ⟨hx,hh⟩ := of_decide_eq_true good
  simp only [label,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨j,_,hw⟩ := List.mem_map.mp (position_mem h.2)
  refine ⟨j+1,Nat.zero_lt_succ _,⟨(decode i).1.sqrt,?_⟩,
    ⟨(↑(hypSquared (decode i)).natAbs.sqrt : ℤ),?_⟩,?_⟩
  · change (decode i).1 = _
    simpa only [pow_two] using hx
  · change hypSquared (decode i) = _
    simpa only [pow_two] using hh
  · change offset (decode i)+(j+1)^2=n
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
  0, 10201, 20402, 30603, 51005, 61206, 10302, 20503, 51106, 132714, 81810, 102212, 132916, 102616, 10303,
  52016, 30805, 173922, 10404, 10505, 154231, 103630, 163620, 244824, 214423, 72114, 72822, 21214, 224624, 174932,
  102216, 275730, 235128, 306838, 20908, 61610, 143925, 246844, 72846, 91910, 338047, 20706, 337845, 93628, 94335,
  336945, 409050, 226644, 11518, 145646, 296738, 40804, 112716, 347348, 336961, 61712, 31210, 177259, 256868, 204222,
  288456, 419267, 81608, 30704, 317973, 155145, 122412, 41006, 286941, 166464, 531058, 388976, 61812, 62318, 288784,
  276134, 450460, 41208, 347743, 53837, 224422, 541672, 30906, 102414, 460863, 459550, 41212, 153318, 431270, 62520,
  331082, 153116, 20604, 490456, 225432, 277952, 300580, 461781, 552268, 133118, 531159, 593072, 10412, 156147, 348802,
  500556, 511666, 93676, 469372, 93652, 429084, 31258, 224826, 623287, 225659, 71710, 654581, 575195, 346834, 42748,
  184123, 410969, 82824, 268664, 51308, 82012, 582770, 664584, 534694, 276361, 146778, 265832, 419352, 321593, 92112,
  327038, 493688, 115141, 41616, 523786, 564110, 187356, 226042, 71508, 574513, 71912, 572266, 644178, 185440, 198793,
  572064, 612868, 156046, 112312, 239371, 77281, 31234, 297167, 144936, 43434, 653470, 572468, 337946, 363205, 21724,
  685790, 42020, 195843, 64240, 114482, 102818, 286840, 553278, 41512, 189076, 383311, 642764, 452278, 51309, 343300,
  173644, 541360, 368448, 339461, 715484, 142814, 336936, 265630, 521059, 145744, 562999, 622463, 430260, 55272, 92314,
  746693, 155945, 461797, 775377, 225028, 837189, 10428, 430588, 123018, 735785, 575312, 317140, 228160, 143828, 122816,
  359661, 329664, 555408, 20822, 552596, 490658, 545198, 562478, 260100, 163418, 673670, 153520, 636704, 146350, 230688,
  469751, 704778, 72830, 828007, 432406, 57013, 532472, 288460, 183618, 388244, 153722, 113322, 269392, 122614, 143218,
  735280, 153924, 246036, 829715, 323201, 768307, 31311, 208468, 164024, 837290, 614989, 21942, 278381, 163216, 846784,
  827190, 123422, 364106, 463615, 173518, 673872, 72721, 414306, 82416, 827392, 123624, 697910, 415013, 63336, 561459,
  133320, 827695, 114333, 104034, 167584, 306636, 664479, 259369, 124840, 156054, 408343, 214928, 429149, 442380, 217757,
  786395, 279281, 402510, 368246, 378952, 205636, 828099, 108490, 338779, 416020, 246848, 291288, 227966, 440991, 394228,
  769519, 11111, 394914, 378557, 848813, 209692, 530654, 286032, 163822, 816888, 215130, 461974, 646198, 624896, 204020,
  205232, 797496, 239977, 512894, 217377, 135288, 490254, 164630, 797597, 72115, 187962, 301587, 779017, 454908, 446429,
  53151, 15401, 868600, 491870, 270482, 61307, 582164, 225230, 143723, 898698, 246440, 696900, 718312, 103930, 765589,
  164848, 664932, 581760, 726594, 616504, 668923, 176751, 500060, 79209, 287684, 34881, 174124, 797294, 103324, 395315,
  249272, 103130, 177769, 100015, 470862, 593274, 654783, 329260, 298480, 489648, 674276, 195334, 389658, 757096, 849107,
  809818, 442683, 51915, 31917, 52723, 218464, 208064, 297259, 594208, 604611, 470696, 326432, 204424, 613474, 328149,
  706596, 52117, 176145, 841435, 393500, 176860, 83288, 377841, 245632, 684780, 950208, 685285, 522574, 594082, 93729,
  426625, 728926, 311190, 597020, 453304, 476038, 86896, 71407, 490355, 562166, 164832, 328048, 613878, 736290, 344007,
  92727, 322542, 571256, 194122, 306434, 367640, 632866, 398950, 276942, 819312, 575296, 300981, 83632, 374512, 357751,
  84856, 115569, 34466, 649051, 102010, 571458, 500354, 889810, 757298, 829412, 584790, 370872, 406425, 413296, 404817,
  476938, 280906, 454525, 263332, 806081, 765378, 510454, 286234, 469852, 857490, 327240, 909000, 737704, 931826, 699728,
  93527, 135240, 197759, 205236, 221295, 415720, 136157, 524199, 69706, 32345, 482603, 668140, 370908, 265226, 397940,
  459449, 215332, 735684, 745885, 491264, 838300, 656096, 104132, 104738, 207660, 127668, 272300, 71921, 440975, 260084,
  500581, 144556, 584916, 109028, 408040, 795678, 204323, 214524, 459348, 82315, 908697, 398748, 267246, 614080, 899910,
  92921, 134533, 135341, 176953, 371684, 604090, 104948, 196757, 238369, 533700, 147274, 395330, 113347, 567645, 680260,
  291320, 285628, 612060, 887689, 204626, 255833, 408848, 297344, 185436, 491466, 369660, 736896, 645996, 708313, 494496,
  791032, 73529, 198365, 395416, 166048, 291692, 435112, 210892, 331296, 357767, 184754, 399379, 267978, 890542, 647334,
  188390, 484421, 628245, 112211, 306030, 336633, 652864, 958894, 357136, 245026, 326634, 357237, 938694, 500152, 867388,
  214625, 775680, 1616, 247248, 818504, 859308, 431169, 767802, 410868, 697708, 31109, 72923, 63126, 238563, 353602,
  124436, 44444, 290884, 252504, 416528, 51115, 520866, 73739, 146560, 16775, 480886, 340092, 351202, 101, 81709,
  202, 61408, 92011, 265428, 306232, 428644, 173720, 377740, 404, 653268, 808, 521160, 307444, 817696, 3232,
  6464, 102, 218565, 321787, 312798, 364207, 436826, 408, 250080, 374108, 294116, 457736, 807201, 134339, 687314,
  545005, 649035, 27178, 385829, 1632, 334528, 153545, 154959, 117690, 230002, 41648]

def seeds : List ℕ := [1, 23, 28, 79, 119, 191, 223, 263, 463, 703, 860, 1052]
def exceptions : List ℕ := 0 ::
  (List.range 4).flatMap fun k => seeds.map fun m => 16^k*m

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


end SquarePair

open SquarePair in
theorem OMA.solution : OMA.R_oeis_a282161_R1.H1 := by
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
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp (List.mem_cons.mp h |>.resolve_left hn.ne')
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp hk
    exact ⟨k,m,by simpa [seeds] using hm,eq.symm⟩
