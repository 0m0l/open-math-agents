import OMAReductions.R_oeis_a242170_R1

-- Step oeis-a242170.R1.H1: hypothesis H1 of reduction oeis-a242170.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 100 → ∃ p : ℕ, p.Prime ∧ p ∣ centralTrinomial n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ centralTrinomial k

namespace OeisA242170H1Proof

open OMA.S_oeis_a242170

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

private lemma fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def fastT (n : ℕ) : ℕ :=
  (List.range (n / 2 + 1)).foldl (fun acc k => acc + fastChoose n (2 * k) * fastChoose (2 * k) k) 0

private lemma foldl_add_eq_sum (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    l.foldl (fun acc k => acc + f k) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma sum_list_range (m : ℕ) (f : ℕ → ℕ) :
    (List.map f (List.range m)).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma fastT_eq (n : ℕ) : fastT n = centralTrinomial n := by
  unfold fastT centralTrinomial
  rw [foldl_add_eq_sum, zero_add, sum_list_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [fastChoose_eq, fastChoose_eq]

private def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m else (if e % 2 = 1 then b else 1) * pm m f (b * b % m) (e / 2) % m

private lemma pm_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → (pm m f b e : ZMod m) = (b : ZMod m) ^ e := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, ZMod.natCast_mod]
  | succ f ih =>
    intro b e he
    have hlt : e / 2 < 2 ^ f := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact he)
    have hsplit : (b : ZMod m) ^ e = (b : ZMod m) ^ (e % 2) * ((b : ZMod m) * b) ^ (e / 2) := by
      conv_lhs => rw [← Nat.mod_add_div e 2]
      rw [pow_add, pow_mul, sq]
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp [ZMod.natCast_mod]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ hlt, ZMod.natCast_mod, Nat.cast_mul, hsplit, h1, pow_one]
    · have h2 : e % 2 = 0 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ hlt, ZMod.natCast_mod, Nat.cast_mul, hsplit, h2, pow_zero, Nat.cast_one]

private lemma lucas_cert (p a : ℕ) (fs : List ℕ)
    (hprod : fs.prod = p - 1) (hlt : p < 2 ^ 129)
    (hfs : ∀ q ∈ fs, q.Prime)
    (hc1 : pm p 129 a (p - 1) = 1 % p)
    (hc2 : fs.all (fun q => pm p 129 a ((p - 1) / q) % p != 1 % p) = true) :
    p.Prime := by
  have hpow : ∀ e, e < 2 ^ 129 → (pm p 129 a e : ZMod p) = (a : ZMod p) ^ e :=
    fun e he => pm_eq p 129 a e he
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow _ (by omega), hc1, ZMod.natCast_mod, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hfs b hb)) (hprod ▸ hd)
    have hv := List.all_eq_true.mp hc2 q hmem
    rw [bne_iff_ne] at hv
    rw [← hpow _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    intro h1
    apply hv
    have h1' : ((pm p 129 a ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [h1, Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1'

private def isSmallPrime (n : ℕ) : Bool :=
  2 ≤ n && n ≤ 1000 && (List.range 32).all (fun d => d < 2 || d * d > n || n % d != 0)

private lemma prime_of_isSmallPrime (n : ℕ) (h : isSmallPrime n = true) : n.Prime := by
  simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h2, hle⟩, hdiv⟩ := h
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun d hlt hd => ?_⟩
  by_contra hd1
  let m := min d (n / d)
  have hm2 : 2 ≤ m := by
    have hnd : 2 ≤ n / d := by
      have hmul := Nat.div_mul_cancel hd
      nlinarith
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hd
      omega
    omega
  have hmsq : m * m ≤ n := by
    have hmul := Nat.div_mul_cancel hd
    have hm1 : m ≤ d := min_le_left _ _
    have hm2' : m ≤ n / d := min_le_right _ _
    nlinarith [Nat.mul_le_mul hm2' hm1]
  have hm32 : m < 32 := by nlinarith
  have hmd : m ∣ n := by
    dsimp only [m]
    rcases le_total d (n / d) with hle' | hle'
    · rwa [min_eq_left hle']
    · rw [min_eq_right hle']
      exact Nat.div_dvd_of_dvd hd
  have htest := hdiv m (List.mem_range.mpr hm32)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at htest
  have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hmd
  omega

private def checkOne (known : List ℕ) (entry : ℕ × ℕ × List ℕ) : Bool :=
  let p := entry.1
  let a := entry.2.1
  let fs := entry.2.2
  decide (fs.prod = p - 1) &&
  decide (p < 2 ^ 129) &&
  fs.all (fun q => isSmallPrime q || known.contains q) &&
  decide (pm p 129 a (p - 1) = 1 % p) &&
  fs.all (fun q => pm p 129 a ((p - 1) / q) % p != 1 % p)

private def checkChain : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | known, e :: rest => checkOne known e && checkChain (e.1 :: known) rest

private lemma primes_of_checkChain (known : List ℕ) (entries : List (ℕ × ℕ × List ℕ))
    (hknown : ∀ q ∈ known, q.Prime)
    (hchain : checkChain known entries = true) :
    ∀ e ∈ entries, e.1.Prime := by
  induction entries generalizing known with
  | nil => intro e he; cases he
  | cons e rest ih =>
    simp only [checkChain, Bool.and_eq_true] at hchain
    have h1 := hchain.1
    simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
    have hePrime : e.1.Prime := by
      apply lucas_cert e.1 e.2.1 e.2.2 h1.1.1.1.1 h1.1.1.1.2 _ h1.1.2 h1.2
      intro q hq
      have hq' := List.all_eq_true.mp h1.1.1.2 q hq
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hq'
      rcases hq' with hs | hk
      · exact prime_of_isSmallPrime q hs
      · exact hknown q hk
    have hknown' : ∀ q ∈ e.1 :: known, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hePrime
      · exact hknown q hq'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hePrime
    · exact ih (e.1 :: known) hknown' hchain.2 x hx'

private def tTable : Array ℕ := #[
  1, 1, 3, 7,
  19, 51, 141, 393,
  1107, 3139, 8953, 25653,
  73789, 212941, 616227, 1787607,
  5196627, 15134931, 44152809, 128996853,
  377379369, 1105350729, 3241135527, 9513228123,
  27948336381, 82176836301, 241813226151, 712070156203,
  2098240353907, 6186675630819, 18252025766941, 53876592856681,
  159114492071763, 470139239360787, 1389754816243449, 4109922421017093,
  12159131877715993, 35986168879543609, 106542797484006471, 315544068167601787,
  934837217271732457, 2770417140954208377, 8212609533895771131, 24352194654450483759,
  72228808291130603703, 214285636273290835239, 635888739568958641449, 1887427033736750828037,
  5603455843421135356413, 16639279789182494873661, 49419934162239477797703, 146809908211050225267003,
  436205201395400255875959, 1296299845800770981294871, 3852976120787983994126457, 11454090403374820987810053,
  34056162405439687297817523, 101274272624239554221148579, 301209398674443711437222121, 895986831890298248688726117,
  2665608276005367141972445389, 7931413625195132933485845789, 23602745006580379641930911907, 70247397779505431442376687383,
  209099036316263774148543463251, 622481170130201072339975857491, 1853323414677693582356103222201, 5518556505043478489204133557253,
  16434163743104205972001982027817, 48945883475857185941477025847689, 145790709970953135458138812465527, 434297544166681706300109126558507,
  1293860694995118081298599613236441, 3855042059099936580124938565149609, 11487117228265155906523774113186123, 34231997388422588678130382724372607,
  102021486605414091702178117984830807, 304080296820632548688921809257611271, 906402684782675643974179816531098249, 2702025455277317626546252336223588133,
  8055493546032345378034184224717759977, 24017537903429183163390175566336055657, 71613946462741668079206163218526740811, 213549584224047642063409640004525083439,
  636841109936174185432282672882962469003, 1899301680043216978094529423510129156331, 5664826399082726983016239686109157154981, 16896951729798410901266644332902270231553,
  50403252759946746026010242231049855772407, 150361471855925331736384348076202514751079, 448581910545737950775083699792561795907509, 1338361793515147347902350809264047956506049,
  3993294236872374187257913566724892894819097, 11915562245500751534018955195709488403625833, 35556800340383329096877686241637440948218711, 106109724395406959283191874366942653358271803,
  316673390172208104330206131072424140225752573, 945129535351684210405041681594405600317036349, 2820940978915214075398705225030454253750164151, 8420135921613053845582092764846007419010010347,
  25134265191388162956642519120384003897467908119
]

private def wTable : Array ℕ := #[
  0, 0, 3, 7,
  19, 17, 47, 131,
  41, 43, 1279, 503,
  113, 2917, 569, 198623,
  14083, 26693, 201611, 42998951,
  41931041, 52635749, 1296973, 169097,
  1451, 1304394227, 107, 233,
  173, 2062225210273, 719, 191,
  31551555041, 6301, 563, 3769,
  967, 9539, 5073466546857451, 4542977,
  9739, 923472380318069459, 1778776160687843, 6997,
  179, 5167, 11378501, 109,
  293, 853, 1830367931934795473989, 193,
  7804681, 14432557, 63883006907, 401,
  11677, 823368070115768733505273, 48732577, 8431,
  2749, 199, 22699, 409,
  11311, 709, 52361, 624744053,
  72383, 691, 3331, 15427,
  300397, 20249, 13640351, 477031,
  1982115882835268242353521749817, 675602617, 457, 1024091,
  1992623, 667293251, 3119, 130434581,
  509, 8293640281926827468568774856271333, 2659, 131861,
  52015740722339263184737092085706765503, 269, 277, 383,
  5801, 5501, 947, 253327996016375185402367538710610995381,
  673, 15335983944431, 283, 2621,
  937
]

private def certChunk0 : List (ℕ × ℕ × List ℕ) := [
  (1117, 2, [2, 2, 3, 3, 31]),
  (1229, 2, [2, 2, 307]),
  (1279, 3, [2, 3, 3, 71]),
  (1451, 2, [2, 5, 5, 29]),
  (1483, 2, [2, 3, 13, 19]),
  (1523, 2, [2, 761]),
  (1559, 19, [2, 19, 41]),
  (1693, 2, [2, 2, 3, 3, 47]),
  (1861, 2, [2, 2, 3, 5, 31]),
  (1907, 2, [2, 953]),
  (2113, 5, [2, 2, 2, 2, 2, 2, 3, 11]),
  (2347, 3, [2, 3, 17, 23]),
  (2383, 5, [2, 3, 397]),
  (2423, 5, [2, 7, 173]),
  (2459, 2, [2, 1229]),
  (2531, 2, [2, 5, 11, 23]),
  (2621, 2, [2, 2, 5, 131]),
  (2659, 2, [2, 3, 443]),
  (2749, 6, [2, 2, 3, 229]),
  (2837, 2, [2, 2, 709]),
  (2917, 5, [2, 2, 3, 3, 3, 3, 3, 3]),
  (3119, 7, [2, 1559]),
  (3251, 6, [2, 5, 5, 5, 13]),
  (3299, 2, [2, 17, 97]),
  (3331, 3, [2, 3, 3, 5, 37]),
  (3389, 3, [2, 2, 7, 11, 11]),
  (3769, 7, [2, 2, 2, 3, 157]),
  (3823, 3, [2, 3, 7, 7, 13]),
  (4003, 2, [2, 3, 23, 29]),
  (4871, 11, [2, 5, 487]),
  (4919, 13, [2, 2459]),
  (5003, 2, [2, 41, 61]),
  (5167, 6, [2, 3, 3, 7, 41]),
  (5437, 5, [2, 2, 3, 3, 151]),
  (5501, 2, [2, 2, 5, 5, 5, 11]),
  (5801, 3, [2, 2, 2, 5, 5, 29]),
  (6131, 2, [2, 5, 613]),
  (6301, 10, [2, 2, 3, 3, 5, 5, 7]),
  (6673, 5, [2, 2, 2, 2, 3, 139]),
  (6997, 5, [2, 2, 3, 11, 53]),
  (8431, 3, [2, 3, 5, 281]),
  (9103, 6, [2, 3, 37, 41])
]

private def certChunk1 : List (ℕ × ℕ × List ℕ) := [
  (9539, 2, [2, 19, 251]),
  (9689, 3, [2, 2, 2, 7, 173]),
  (9739, 3, [2, 3, 3, 541]),
  (9743, 5, [2, 4871]),
  (10061, 3, [2, 2, 5, 503]),
  (11071, 3, [2, 3, 3, 3, 5, 41]),
  (11311, 3, [2, 3, 5, 13, 29]),
  (11443, 2, [2, 3, 1907]),
  (11677, 2, [2, 2, 3, 7, 139]),
  (12041, 3, [2, 2, 2, 5, 7, 43]),
  (14083, 3, [2, 3, 2347]),
  (15427, 2, [2, 3, 3, 857]),
  (15901, 10, [2, 2, 3, 5, 5, 53]),
  (16921, 17, [2, 2, 2, 3, 3, 5, 47]),
  (18757, 2, [2, 2, 3, 3, 521]),
  (20123, 2, [2, 10061]),
  (20161, 13, [2, 2, 2, 2, 2, 2, 3, 3, 5, 7]),
  (20249, 3, [2, 2, 2, 2531]),
  (21701, 2, [2, 2, 5, 5, 7, 31]),
  (21839, 11, [2, 61, 179]),
  (22699, 12, [2, 3, 3, 13, 97]),
  (23209, 31, [2, 2, 2, 3, 967]),
  (24113, 3, [2, 2, 2, 2, 11, 137]),
  (25033, 5, [2, 2, 2, 3, 7, 149]),
  (26393, 3, [2, 2, 2, 3299]),
  (26693, 2, [2, 2, 6673]),
  (28409, 3, [2, 2, 2, 53, 67]),
  (31277, 2, [2, 2, 7, 1117]),
  (36191, 7, [2, 5, 7, 11, 47]),
  (37649, 3, [2, 2, 2, 2, 13, 181]),
  (39719, 7, [2, 7, 2837]),
  (44987, 2, [2, 83, 271]),
  (49277, 2, [2, 2, 97, 127]),
  (50587, 14, [2, 3, 8431]),
  (52361, 6, [2, 2, 2, 5, 7, 11, 17]),
  (56401, 13, [2, 2, 2, 2, 3, 5, 5, 47]),
  (64661, 2, [2, 2, 5, 53, 61]),
  (72383, 5, [2, 36191]),
  (78163, 3, [2, 3, 7, 1861]),
  (99991, 6, [2, 3, 3, 5, 11, 101]),
  (102409, 7, [2, 2, 2, 3, 17, 251]),
  (119101, 10, [2, 2, 3, 5, 5, 397])
]

private def certChunk2 : List (ℕ × ℕ × List ℕ) := [
  (122839, 3, [2, 3, 59, 347]),
  (131861, 2, [2, 2, 5, 19, 347]),
  (136403, 2, [2, 7, 9743]),
  (169097, 3, [2, 2, 2, 23, 919]),
  (198623, 5, [2, 47, 2113]),
  (201611, 2, [2, 5, 20161]),
  (262069, 6, [2, 2, 3, 21839]),
  (272807, 5, [2, 136403]),
  (295663, 3, [2, 3, 49277]),
  (300397, 2, [2, 2, 3, 25033]),
  (320741, 2, [2, 2, 5, 7, 29, 79]),
  (477031, 15, [2, 3, 5, 15901]),
  (507631, 3, [2, 3, 5, 16921]),
  (781631, 7, [2, 5, 78163]),
  (996311, 7, [2, 5, 7, 43, 331]),
  (1024091, 6, [2, 5, 102409]),
  (1196267, 2, [2, 251, 2383]),
  (1296973, 7, [2, 2, 3, 3, 3, 3, 4003]),
  (1992623, 5, [2, 996311]),
  (2165393, 3, [2, 2, 2, 2, 17, 19, 419]),
  (2199803, 2, [2, 11, 99991]),
  (2741119, 3, [2, 3, 409, 1117]),
  (4055461, 6, [2, 2, 3, 5, 257, 263]),
  (4249807, 3, [2, 3, 11, 19, 3389]),
  (4542977, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 467]),
  (4645169, 3, [2, 2, 2, 2, 11, 26393]),
  (7804681, 21, [2, 2, 2, 3, 5, 13, 5003]),
  (7932517, 2, [2, 2, 3, 23, 41, 701]),
  (11378501, 2, [2, 2, 5, 5, 5, 7, 3251]),
  (13640351, 7, [2, 5, 5, 272807]),
  (14432557, 2, [2, 2, 3, 811, 1483]),
  (17626949, 2, [2, 2, 37, 119101]),
  (17666801, 6, [2, 2, 2, 2, 5, 5, 29, 1523]),
  (20696411, 6, [2, 5, 7, 295663]),
  (41931041, 3, [2, 2, 2, 2, 2, 5, 262069]),
  (42998951, 7, [2, 5, 5, 17, 50587]),
  (48732577, 5, [2, 2, 2, 2, 2, 3, 507631]),
  (52635749, 2, [2, 2, 11, 1196267]),
  (118994597, 2, [2, 2, 7, 4249807]),
  (130434581, 2, [2, 2, 5, 281, 23209]),
  (141334409, 3, [2, 2, 2, 17666801]),
  (207178897, 15, [2, 2, 2, 2, 3, 179, 24113])
]

private def certChunk3 : List (ℕ × ℕ × List ℕ) := [
  (348635249, 3, [2, 2, 2, 2, 13, 59, 28409]),
  (493496453, 2, [2, 2, 6131, 20123]),
  (624744053, 2, [2, 2, 71, 2199803]),
  (667293251, 2, [2, 5, 5, 5, 13, 23, 79, 113]),
  (675602617, 5, [2, 2, 2, 3, 13, 2165393]),
  (933978809, 3, [2, 2, 2, 7, 7, 61, 139, 281]),
  (1304394227, 2, [2, 37, 17626949]),
  (6581868023, 5, [2, 191, 383, 44987]),
  (7973036327, 5, [2, 983, 4055461]),
  (8649063757, 2, [2, 2, 3, 3, 11071, 21701]),
  (31551555041, 7, [2, 2, 2, 2, 2, 5, 19, 907, 11443]),
  (63883006907, 2, [2, 83, 9689, 39719]),
  (111622508579, 2, [2, 7, 7973036327]),
  (155866867799, 11, [2, 1693, 3823, 12041]),
  (268449141731, 2, [2, 5, 7, 11, 348635249]),
  (328668637699, 2, [2, 3, 3, 37, 493496453]),
  (2062225210273, 13, [2, 2, 2, 2, 2, 3, 23, 933978809]),
  (3648489693619, 2, [2, 3, 7, 11, 43, 67, 2741119]),
  (15335983944431, 19, [2, 5, 127, 37649, 320741]),
  (112068998613317, 2, [2, 2, 251, 111622508579]),
  (1778776160687843, 2, [2, 163, 829, 6581868023]),
  (1951263379834229, 2, [2, 2, 56401, 8649063757]),
  (3012918405723139, 3, [2, 3, 11, 89, 64661, 7932517]),
  (5073466546857451, 3, [2, 3, 5, 5, 7, 31, 155866867799]),
  (6403924611094793, 3, [2, 2, 2, 739, 9103, 118994597]),
  (923472380318069459, 2, [2, 67, 1559, 31277, 141334409]),
  (2110898690160384409, 7, [2, 2, 2, 3, 5437, 781631, 20696411]),
  (1830367931934795473989, 2, [2, 2, 3, 3, 3, 4645169, 3648489693619]),
  (20373341982146953703549, 2, [2, 2, 2423, 18757, 112068998613317]),
  (823368070115768733505273, 5, [2, 2, 2, 3, 3, 43, 271, 607, 4919, 328668637699]),
  (4685868655893799351816271, 11, [2, 5, 23, 20373341982146953703549]),
  (1817186740124195326154420433013, 2, [2, 2, 3, 41, 61, 97, 207178897, 3012918405723139]),
  (1982115882835268242353521749817, 3, [2, 2, 2, 11, 43, 268449141731, 1951263379834229]),
  (7789119605022351480194233615709309, 2, [2, 2, 17, 199, 122839, 4685868655893799351816271]),
  (8293640281926827468568774856271333, 2, [2, 2, 7, 163, 1817186740124195326154420433013]),
  (52015740722339263184737092085706765503, 5, [2, 3, 3, 7, 53, 7789119605022351480194233615709309]),
  (253327996016375185402367538710610995381, 2, [2, 2, 5, 937, 6403924611094793, 2110898690160384409])
]

private def known0 : List ℕ := []
private def known1 : List ℕ := certChunk0.reverse.map Prod.fst ++ known0
private def known2 : List ℕ := certChunk1.reverse.map Prod.fst ++ known1
private def known3 : List ℕ := certChunk2.reverse.map Prod.fst ++ known2
private def known4 : List ℕ := certChunk3.reverse.map Prod.fst ++ known3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma check_chunk0 : checkChain known0 certChunk0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma check_chunk1 : checkChain known1 certChunk1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma check_chunk2 : checkChain known2 certChunk2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma check_chunk3 : checkChain known3 certChunk3 = true := by decide +kernel

private lemma known_primes_step (k : List ℕ) (c : List (ℕ × ℕ × List ℕ))
    (hk : ∀ q ∈ k, q.Prime) (hc : checkChain k c = true) :
    ∀ q ∈ c.reverse.map Prod.fst ++ k, q.Prime := by
  have hcp := primes_of_checkChain k c hk hc
  intro q hq
  rcases List.mem_append.mp hq with hm | hm
  · rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    exact hcp e (List.mem_reverse.mp he)
  · exact hk q hm

private lemma all_known_prime : ∀ q ∈ known4, q.Prime := by
  have h0 : ∀ q ∈ known0, q.Prime := fun q hq => by cases hq
  have h1 : ∀ q ∈ known1, q.Prime := known_primes_step known0 certChunk0 h0 check_chunk0
  have h2 : ∀ q ∈ known2, q.Prime := known_primes_step known1 certChunk1 h1 check_chunk1
  have h3 : ∀ q ∈ known3, q.Prime := known_primes_step known2 certChunk2 h2 check_chunk2
  have h4 : ∀ q ∈ known4, q.Prime := known_primes_step known3 certChunk3 h3 check_chunk3
  exact h4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma fastT_table_ok : ∀ i : Fin 101, fastT i.val = tTable[i.val]! := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma witnesses_ok : ∀ i : Fin 99,
    let n := i.val + 2
    let p := wTable[n]!
    (isSmallPrime p || known4.contains p) = true ∧
    tTable[n]! % p = 0 ∧
    (List.range (n - 1)).all (fun j => tTable[j + 1]! % p != 0) = true := by decide +kernel

end OeisA242170H1Proof

theorem OMA.solution : OMA.R_oeis_a242170_R1.H1 := by
  open OMA.S_oeis_a242170 OeisA242170H1Proof in
  intro n hn1 hn100
  have hok := witnesses_ok ⟨n - 2, by omega⟩
  have hn2 : n - 2 + 2 = n := by omega
  dsimp only at hok
  rw [hn2] at hok
  obtain ⟨hpr, hdiv, hprim⟩ := hok
  refine ⟨wTable[n]!, ?_, ?_, ?_⟩
  · simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpr
    rcases hpr with hs | hk
    · exact prime_of_isSmallPrime _ hs
    · exact all_known_prime _ hk
  · have hT : centralTrinomial n = tTable[n]! := by
      rw [← fastT_eq, fastT_table_ok ⟨n, by omega⟩]
    rw [hT]
    exact Nat.dvd_of_mod_eq_zero hdiv
  · intro k hk0 hkn hdvd
    have hT : centralTrinomial k = tTable[k]! := by
      rw [← fastT_eq, fastT_table_ok ⟨k, by omega⟩]
    rw [hT] at hdvd
    have hmem : k - 1 ∈ List.range (n - 1) := List.mem_range.mpr (by omega)
    have hne := List.all_eq_true.mp hprim (k - 1) hmem
    rw [show k - 1 + 1 = k by omega, bne_iff_ne] at hne
    exact hne (Nat.mod_eq_zero_of_dvd hdvd)
