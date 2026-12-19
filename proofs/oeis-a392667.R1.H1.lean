-- Credit: @longvvy
import OMAReductions.R_oeis_a392667_R1

open Polynomial OMA.S_oeis_a392667

namespace A392667Proof

/-! ### Part 1: Truncated polynomial arithmetic mod `X ^ 100` for Ramanujan's `tau` -/

private noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: as => C a + X * toPoly as

private lemma coeff_toPoly (l : List ℤ) (i : ℕ) : (toPoly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [toPoly]
  | cons a as ih =>
    cases i with
    | zero => simp [toPoly]
    | succ i =>
      rw [toPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih]
      rfl

private lemma coeff_mul_one_sub_X_pow (P : ℤ[X]) (d i : ℕ) :
    (P * (1 - X ^ d)).coeff i = P.coeff i - if d ≤ i then P.coeff (i - d) else 0 := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']

private lemma coeff_mul_one_sub_X_pow_lt (P : ℤ[X]) (d i : ℕ) (hi : i < d) :
    (P * (1 - X ^ d)).coeff i = P.coeff i := by
  rw [coeff_mul_one_sub_X_pow, if_neg (by omega), sub_zero]

private lemma coeff_mul_one_sub_X_pow_pow_lt (P : ℤ[X]) (d e i : ℕ) (hi : i < d) :
    (P * (1 - X ^ d) ^ e).coeff i = P.coeff i := by
  induction e generalizing P with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', ← mul_assoc, ih (P * (1 - X ^ d)), coeff_mul_one_sub_X_pow_lt P d i hi]

private lemma coeff_mul_eq_of_eq_lt {P₁ P₂ Q₁ Q₂ : ℤ[X]} {N : ℕ}
    (hP : ∀ i < N, P₁.coeff i = P₂.coeff i)
    (hQ : ∀ i < N, Q₁.coeff i = Q₂.coeff i) :
    ∀ i < N, (P₁ * Q₁).coeff i = (P₂ * Q₂).coeff i := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x.1 + x.2 = i := by simpa using hx
  rw [hP x.1 (by omega), hQ x.2 (by omega)]

private def stepList (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (· - ·) a (List.replicate d 0 ++ a)

private lemma stepList_length (a : List ℤ) (d : ℕ) : (stepList a d).length = a.length := by
  simp [stepList]

private lemma stepList_getD (a : List ℤ) (d i : ℕ) (hi : i < a.length) :
    (stepList a d).getD i 0 = a.getD i 0 - if d ≤ i then a.getD (i - d) 0 else 0 := by
  unfold stepList
  have h1 : i < (List.replicate d (0 : ℤ) ++ a).length := by simp; omega
  have h2 : i < (List.zipWith (fun x1 x2 => x1 - x2) a (List.replicate d 0 ++ a)).length := by
    simp; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem hi,
    Option.getD_some, Option.getD_some, List.getElem_zipWith]
  congr 1
  by_cases hdi : d ≤ i
  · rw [if_pos hdi, List.getElem_append_right (by simp; omega)]
    have h3 : i - d < a.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]
  · rw [if_neg hdi, List.getElem_append_left (by simp; omega)]
    simp

private def mulList : List ℤ → List ℤ → List ℤ
  | [], _ => List.replicate 100 0
  | a :: as, b =>
    let rest := mulList as b
    if a = 0 then (0 :: rest).take 100
    else List.zipWith (fun x y => a * x + y) b (0 :: rest)

private lemma mulList_length (a b : List ℤ) (hb : b.length = 100) :
    (mulList a b).length = 100 := by
  induction a with
  | nil => simp [mulList]
  | cons x xs ih =>
    simp only [mulList]
    split_ifs <;> simp [ih, hb]

private lemma mulList_getD (a b : List ℤ) (hb : b.length = 100) :
    ∀ i < 100, (mulList a b).getD i 0 = (toPoly a * toPoly b).coeff i := by
  induction a with
  | nil =>
    intro i hi
    simp only [mulList, toPoly, zero_mul, coeff_zero, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, if_pos hi, Option.getD_some]
  | cons x xs ih =>
    intro i hi
    have hrest : (mulList xs b).length = 100 := mulList_length xs b hb
    have hpoly : (toPoly (x :: xs) * toPoly b).coeff i =
        x * b.getD i 0 + (if i = 0 then 0 else (mulList xs b).getD (i - 1) 0) := by
      rw [toPoly, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_toPoly]
      cases i with
      | zero => simp
      | succ i =>
        simp only [coeff_X_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih i (by omega)]
    rw [hpoly]
    simp only [mulList]
    by_cases hx : x = 0
    · rw [if_pos hx, hx, zero_mul, zero_add]
      have ht : i < (((0 : ℤ) :: mulList xs b).take 100).length := by simp [hrest]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some,
        List.getElem_take]
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < (mulList xs b).length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    · rw [if_neg hx]
      have hz : i < (List.zipWith (fun u v => x * u + v) b ((0 : ℤ) :: mulList xs b)).length := by
        simp [hb, hrest]; omega
      have hbi : i < b.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some,
        List.getElem_zipWith, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi,
        Option.getD_some]
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < (mulList xs b).length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

private def initList : List ℤ := 1 :: List.replicate 99 0

private def prodList : ℕ → List ℤ
  | 0 => initList
  | m + 1 => stepList (prodList m) (m + 1)

private lemma prodList_length (m : ℕ) : (prodList m).length = 100 := by
  induction m with
  | zero => simp [prodList, initList]
  | succ m ih => rw [prodList, stepList_length, ih]

private lemma prodList_coeff (m : ℕ) :
    ∀ i < 100, (∏ d ∈ Finset.Icc 1 m, ((1 : ℤ[X]) - X ^ d)).coeff i = (prodList m).getD i 0 := by
  induction m with
  | zero =>
    intro i hi
    simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, prodList, initList]
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < 99 := by omega
      rw [coeff_one, if_neg (Nat.succ_ne_zero i), List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_replicate, if_pos hi', Option.getD_some]
  | succ m ih =>
    intro i hi
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.prod_insert hnot, mul_comm, coeff_mul_one_sub_X_pow]
    rw [prodList, stepList_getD _ _ i (by rw [prodList_length]; exact hi)]
    rw [ih i hi]
    congr 1
    by_cases hle : m + 1 ≤ i
    · rw [if_pos hle, if_pos hle, ih (i - (m + 1)) (by omega)]
    · rw [if_neg hle, if_neg hle]

private def pentList : List ℤ :=
[
  1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0,
  -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0
]

private lemma prodList_100_eq : prodList 100 = pentList := by decide +kernel

private def tauList : List ℤ :=
[
  1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920,
  534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760,
  -4219488, -12830688, 18643272, 21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840,
  -52843168, -196706304, 134722224, 165742416, -80873520, 167282496, -182213314, -255874080, -145589976, 408038400,
  308120442, 101267712, -17125708, -786948864, -548895690, -447438528, 2687348496, 248758272, -1696965207, 611981400,
  -1740295368, 850430336, -1596055698, 1758697920, 2582175960, -1414533120, 2686677840, -3081759120, -5189203740, -1791659520,
  6956478662, 1268236032, 1902838392, 2699296768, -2790474540, -3233333376, -15481826884, 10165534848, 4698104544, 1940964480,
  9791485272, -9600560640, 1463791322, 4373119536, -6425804700, -15693610240, -8951543328, 3494159424, 38116845680, 4767866880,
  1665188361, -7394890608, -29335099668, 6211086336, -33355661220, 411016992, 32358470760, 45164021760, -24992917110, 13173496560,
  9673645072, -27442896384, -13316478336, -64496363904, 51494658600, -49569988608, 75013568546, 40727164968, -60754911516, 37534859200
]

private def p24List : List ℤ :=
  let p2 := mulList pentList pentList
  let p4 := mulList p2 p2
  let p8 := mulList p4 p4
  let p16 := mulList p8 p8
  mulList p16 p8

private lemma p24_eq_tauList : p24List = tauList := by decide +kernel

private lemma pentList_length : pentList.length = 100 := by decide

private lemma prod_100_pow24_coeff :
    ∀ i < 100, ((∏ d ∈ Finset.Icc 1 100, ((1 : ℤ[X]) - X ^ d)) ^ 24).coeff i = tauList.getD i 0 := by
  set P : ℤ[X] := ∏ d ∈ Finset.Icc 1 100, ((1 : ℤ[X]) - X ^ d)
  have hP : ∀ i < 100, P.coeff i = (toPoly pentList).coeff i := by
    intro i hi
    rw [coeff_toPoly, ← prodList_100_eq]
    exact prodList_coeff 100 i hi
  set p2 := mulList pentList pentList
  set p4 := mulList p2 p2
  set p8 := mulList p4 p4
  set p16 := mulList p8 p8
  have hp2_len : p2.length = 100 := mulList_length _ _ pentList_length
  have hp4_len : p4.length = 100 := mulList_length _ _ hp2_len
  have hp8_len : p8.length = 100 := mulList_length _ _ hp4_len
  have hp16_len : p16.length = 100 := mulList_length _ _ hp8_len
  have h2 : ∀ i < 100, (P ^ 2).coeff i = (toPoly p2).coeff i := by
    intro i hi
    rw [pow_two, coeff_mul_eq_of_eq_lt hP hP i hi, coeff_toPoly, mulList_getD _ _ pentList_length i hi]
  have h4 : ∀ i < 100, (P ^ 4).coeff i = (toPoly p4).coeff i := by
    intro i hi
    rw [show P ^ 4 = P ^ 2 * P ^ 2 by ring, coeff_mul_eq_of_eq_lt h2 h2 i hi,
      coeff_toPoly, mulList_getD _ _ hp2_len i hi]
  have h8 : ∀ i < 100, (P ^ 8).coeff i = (toPoly p8).coeff i := by
    intro i hi
    rw [show P ^ 8 = P ^ 4 * P ^ 4 by ring, coeff_mul_eq_of_eq_lt h4 h4 i hi,
      coeff_toPoly, mulList_getD _ _ hp4_len i hi]
  have h16 : ∀ i < 100, (P ^ 16).coeff i = (toPoly p16).coeff i := by
    intro i hi
    rw [show P ^ 16 = P ^ 8 * P ^ 8 by ring, coeff_mul_eq_of_eq_lt h8 h8 i hi,
      coeff_toPoly, mulList_getD _ _ hp8_len i hi]
  intro i hi
  rw [show P ^ 24 = P ^ 16 * P ^ 8 by ring, coeff_mul_eq_of_eq_lt h16 h8 i hi,
    ← mulList_getD p16 p8 hp8_len i hi]
  exact congrArg (fun l => l.getD i 0) p24_eq_tauList

private lemma tau_eq_tauList {k : ℕ} (hk1 : 1 ≤ k) (hk100 : k ≤ 100) :
    tau k = tauList.getD (k - 1) 0 := by
  unfold tau
  have htrunc : ∀ m : ℕ, k ≤ m →
      (∏ d ∈ Finset.Icc 1 m, ((1 : ℤ[X]) - X ^ d) ^ 24).coeff (k - 1) =
        (∏ d ∈ Finset.Icc 1 k, ((1 : ℤ[X]) - X ^ d) ^ 24).coeff (k - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hkm : k = m + 1
      · subst hkm; rfl
      · have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, Finset.prod_insert hnot, mul_comm,
          coeff_mul_one_sub_X_pow_pow_lt _ (m + 1) 24 (k - 1) (by omega)]
        exact ih (by omega)
  rw [← htrunc 100 hk100, Finset.prod_pow]
  exact prod_100_pow24_coeff (k - 1) (by omega)

/-! ### Part 2: Fast Nat lookup tree for `c k = tau k * (tau k - 1) ≥ 0` -/

private def cNat (k : ℕ) : ℕ :=
  if k ≤ 50 then
    if k ≤ 25 then
      if k ≤ 13 then
        if k ≤ 7 then
          if k ≤ 4 then
            if k ≤ 2 then
              if k ≤ 1 then
                0
              else
                600
            else
              if k ≤ 3 then
                63252
              else
                2168256
          else
            if k ≤ 6 then
              if k ≤ 5 then
                23324070
              else
                36584352
            else
              280378280
        else
          if k ≤ 10 then
            if k ≤ 9 then
              if k ≤ 8 then
                7136785920
              else
                12914845092
            else
              13437562320
          else
            if k ≤ 12 then
              if k ≤ 11 then
                285809455932
              else
                137599822080
            else
              333781774382
      else
        if k ≤ 19 then
          if k ≤ 16 then
            if k ≤ 15 then
              if k ≤ 14 then
                161487842880
              else
                1481477248440
            else
              974436495360
          else
            if k ≤ 18 then
              if k ≤ 17 then
                47691931318290
              else
                7438882587192
            else
              113665865754980
        else
          if k ≤ 22 then
            if k ≤ 21 then
              if k ≤ 20 then
                50548694367360
              else
                17804083201632
            else
              164626567384032
          else
            if k ≤ 24 then
              if k ≤ 23 then
                347571572222712
              else
                453219796592640
            else
              650210501099850
    else
      if k ≤ 38 then
        if k ≤ 32 then
          if k ≤ 29 then
            if k ≤ 27 then
              if k ≤ 26 then
                192257955401232
              else
                5369823638925480
            else
              if k ≤ 28 then
                607482865773056
              else
                16488262499550270
          else
            if k ≤ 31 then
              if k ≤ 30 then
                853331625397440
              else
                2792400457119392
            else
              38693370230046720
        else
          if k ≤ 35 then
            if k ≤ 34 then
              if k ≤ 33 then
                18150077504783952
              else
                27470548295774640
            else
              6540526318063920
          else
            if k ≤ 37 then
              if k ≤ 36 then
                27983433300707520
              else
                33201691981075910
            else
              65471545071720480
      else
        if k ≤ 44 then
          if k ≤ 41 then
            if k ≤ 40 then
              if k ≤ 39 then
                21196441257270552
              else
                166495335466521600
            else
              94938206470154922
          else
            if k ≤ 43 then
              if k ≤ 42 then
                10255149392447232
              else
                293289891626972
            else
              619288515337839360
        else
          if k ≤ 47 then
            if k ≤ 46 then
              if k ≤ 45 then
                301286479049471790
              else
                200201236786245312
            else
              7221841936266113520
          else
            if k ≤ 49 then
              if k ≤ 48 then
                61880677639667712
              else
                2879690915465518056
            else
              374521233333978600
  else
    if k ≤ 75 then
      if k ≤ 63 then
        if k ≤ 57 then
          if k ≤ 54 then
            if k ≤ 52 then
              if k ≤ 51 then
                3028627969622550792
              else
                723231755538642560
            else
              if k ≤ 53 then
                2547393792714322902
              else
                3093018372053628480
          else
            if k ≤ 56 then
              if k ≤ 55 then
                6667632685819745640
              else
                2000903948991467520
            else
              7218237813260387760
        else
          if k ≤ 60 then
            if k ≤ 59 then
              if k ≤ 58 then
                9497239276784933520
              else
                26927835460419191340
            else
              3210043837398289920
          else
            if k ≤ 62 then
              if k ≤ 61 then
                48392595367904831582
              else
                1608422631594868992
            else
              3620793944166307272
      else
        if k ≤ 69 then
          if k ≤ 66 then
            if k ≤ 65 then
              if k ≤ 64 then
                7286203039035949056
              else
                7786748161178686140
            else
              10454444723588890752
          else
            if k ≤ 68 then
              if k ≤ 67 then
                239686963681626976340
              else
                103338098735736848256
            else
              22072186301655343392
        else
          if k ≤ 72 then
            if k ≤ 71 then
              if k ≤ 70 then
                3767343110680705920
              else
                95873183822001428712
            else
              92170764611917770240
          else
            if k ≤ 74 then
              if k ≤ 73 then
                2142685032898716362
              else
                19124174471771735760
            else
              41290966048967894700
    else
      if k ≤ 88 then
        if k ≤ 82 then
          if k ≤ 79 then
            if k ≤ 77 then
              if k ≤ 76 then
                246289402380726467840
              else
                80130127962012858912
            else
              if k ≤ 78 then
                12209150076833852352
              else
                1452893924554817816720
          else
            if k ≤ 81 then
              if k ≤ 80 then
                22732554580633067520
              else
                2772852275944677960
            else
              54684407111681500272
        else
          if k ≤ 85 then
            if k ≤ 84 then
              if k ≤ 83 then
                860548072560828809892
              else
                38577593467034818560
            else
              1112600135456767549620
          else
            if k ≤ 87 then
              if k ≤ 86 then
                168934967301711072
              else
                1047070629893416506840
            else
              2039788861492589475840
      else
        if k ≤ 94 then
          if k ≤ 91 then
            if k ≤ 90 then
              if k ≤ 89 then
                624645905692323669210
              else
                173541011603158337040
            else
              93579408969356240112
          else
            if k ≤ 93 then
              if k ≤ 92 then
                753112561970403171840
              else
                177328595286473807232
            else
              4159780956901690485120
        else
          if k ≤ 97 then
            if k ≤ 96 then
              if k ≤ 95 then
                2651699864279059301400
              else
                2457183770646819766272
            else
              5627035465930426985570
          else
            if k ≤ 99 then
              if k ≤ 98 then
                1658701966289959276056
              else
                3691159273377744329772
            else
              1408865655126289780800

private lemma cNat_matches_tauList :
    (List.range 100).all (fun i =>
      let t := tauList.getD i 0
      decide ((cNat (i + 1) : ℤ) = t * (t - 1))) = true := by decide +kernel

private lemma c_eq_cNat {k : ℕ} (hk1 : 1 ≤ k) (hk100 : k ≤ 100) : c k = (cNat k : ℤ) := by
  have hmem : k - 1 ∈ List.range 100 := List.mem_range.mpr (by omega)
  have h := of_decide_eq_true ((List.all_eq_true.mp cNat_matches_tauList) (k - 1) hmem)
  have hk' : k - 1 + 1 = k := by omega
  rw [hk'] at h
  unfold c
  rw [tau_eq_tauList hk1 hk100, h]

/-! ### Part 3: Minimal separating prime moduli `mAt n` and plateau checks -/

def mAt (n : ℕ) : ℕ :=
  if n ≤ 26 then
    if n ≤ 9 then
      if n ≤ 3 then
        if n ≤ 2 then
          if n ≤ 1 then
            1
          else
            7
        else
          11
      else
        if n ≤ 6 then
          if n ≤ 5 then
            13
          else
            19
        else
          29
    else
      if n ≤ 16 then
        if n ≤ 11 then
          if n ≤ 10 then
            43
          else
            47
        else
          89
      else
        if n ≤ 18 then
          97
        else
          173
  else
    if n ≤ 51 then
      if n ≤ 36 then
        if n ≤ 35 then
          if n ≤ 33 then
            257
          else
            397
        else
          433
      else
        if n ≤ 37 then
          625
        else
          641
    else
      if n ≤ 76 then
        if n ≤ 65 then
          if n ≤ 64 then
            751
          else
            1153
        else
          1831
      else
        if n ≤ 81 then
          1993
        else
          2251

private lemma mAt_step_le : ∀ n : Fin 100, mAt n.val ≤ mAt (n.val + 1) := by decide +kernel

private lemma mAt_mono_le100 {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 100) : mAt a ≤ mAt b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h1 : a + k < 100 := by omega
    exact le_trans (ih (by omega) (by omega)) (mAt_step_le ⟨a + k, h1⟩)

private lemma mAt_le_2251_of_le100 : ∀ n : Fin 101, mAt n.val ≤ 2251 := by decide +kernel

private def primeList : List ℕ :=
  [7, 11, 13, 19, 29, 43, 47, 89, 97, 173, 257, 397, 433, 641, 751, 1153, 1831, 1993, 2251]

private lemma primeList_prime : ∀ p ∈ primeList, p.Prime := by
  intro p hp
  simp only [primeList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma mAt_in_primeList :
    ∀ n : Fin 101, 2 ≤ n.val → n.val ≠ 37 → mAt n.val ∈ primeList := by decide +kernel

lemma mAt_prime {n : ℕ} (h1 : 1 ≤ n) (h100 : n ≤ 100) (hne1 : n ≠ 1) (hne37 : n ≠ 37) :
    (mAt n).Prime :=
  primeList_prime (mAt n) (mAt_in_primeList ⟨n, by omega⟩ (show 2 ≤ n by omega) hne37)

private lemma separates_anti {n₁ n₂ m : ℕ} (hle : n₁ ≤ n₂) (h : Separates n₂ m) :
    Separates n₁ m :=
  ⟨h.1, fun i j hi hij hj => h.2 i j hi hij (le_trans hj hle)⟩

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupBool xs

private lemma nodup_of_nodupBool {l : List ℕ} (h : nodupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := by
      intro hmem
      have : xs.elem x = true := List.elem_eq_true_of_mem hmem
      rw [this] at h
      exact Bool.false_ne_true h.1.symm
    exact List.nodup_cons.mpr ⟨hnot, ih h.2⟩

private def checkSep (n m : ℕ) : Bool :=
  nodupBool ((List.range n).map (fun i => cNat (i + 1) % m))

private lemma separates_of_checkSep {n m : ℕ} (hm : 0 < m) (hn : n ≤ 100)
    (h : checkSep n m = true) : Separates n m := by
  refine ⟨hm, fun i j hi hij hj hmod => ?_⟩
  have hnd : ((List.range n).map (fun t => cNat (t + 1) % m)).Nodup :=
    nodup_of_nodupBool h
  have hinj := (List.nodup_map_iff_inj_on (List.nodup_range)).mp hnd
  have hi' : i - 1 ∈ List.range n := List.mem_range.mpr (by omega)
  have hj' : j - 1 ∈ List.range n := List.mem_range.mpr (by omega)
  have hci : c i = (cNat (i - 1 + 1) : ℤ) := by
    rw [Nat.sub_add_cancel hi]; exact c_eq_cNat hi (by omega)
  have hcj : c j = (cNat (j - 1 + 1) : ℤ) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]; exact c_eq_cNat (by omega) (by omega)
  rw [hci, hcj] at hmod
  have hmod' : cNat (i - 1 + 1) % m = cNat (j - 1 + 1) % m := by
    exact_mod_cast hmod
  have hidx := hinj (i - 1) hi' (j - 1) hj' hmod'
  omega

private def plateaus : List (ℕ × ℕ) :=
  [(2,7),(3,11),(5,13),(6,19),(9,29),(10,43),(11,47),(16,89),(18,97),(26,173),
   (33,257),(35,397),(36,433),(51,641),(64,751),(65,1153),(76,1831),(81,1993),(100,2251)]

private lemma plateaus_ok :
    plateaus.all (fun p => decide (0 < p.2 ∧ p.1 ≤ 100) && checkSep p.1 p.2) = true := by
  decide +kernel

private lemma plateau_cover :
    ∀ n : Fin 101, 2 ≤ n.val → n.val ≠ 37 →
      plateaus.any (fun p => decide (n.val ≤ p.1 ∧ mAt n.val = p.2)) = true := by
  decide +kernel

lemma separates_mAt {n : ℕ} (h1 : 1 ≤ n) (h100 : n ≤ 100) (hne1 : n ≠ 1) (hne37 : n ≠ 37) :
    Separates n (mAt n) := by
  have hcov := plateau_cover ⟨n, by omega⟩ (show 2 ≤ n by omega) hne37
  obtain ⟨⟨a, b⟩, hmem, hcond⟩ := List.any_eq_true.mp hcov
  have hcond' := of_decide_eq_true hcond
  have hok := (List.all_eq_true.mp plateaus_ok) (a, b) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [hcond'.2]
  exact separates_anti hcond'.1 (separates_of_checkSep hok.1.1 hok.1.2 hok.2)

/-! ### Part 4: Minimality via 1D collision witnesses for all `1 ≤ d < 2251` -/

private def checkWit (d : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (i, j) :: rest =>
    decide (1 ≤ i ∧ i < j ∧ j ≤ 100 ∧ mAt (j - 1) ≤ d ∧ cNat i % d = cNat j % d)
      && checkWit (d + 1) rest

private lemma checkWit_sound {start : ℕ} {L : List (ℕ × ℕ)} (h : checkWit start L = true)
    {d : ℕ} (hlo : start ≤ d) (hhi : d < start + L.length) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 100 ∧ mAt (j - 1) ≤ d ∧ cNat i % d = cNat j % d := by
  induction L generalizing start with
  | nil => simp at hhi; omega
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : d = start
    · subst heq
      exact ⟨i, j, h.1⟩
    · simp only [List.length_cons] at hhi
      exact ih h.2 (by omega) (by omega)

private def wits0 : List (ℕ × ℕ) :=
[
  (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,2), (1,3), (1,2), (3,4), (1,2), (4,6), (1,3), (1,2),
  (1,4), (3,6), (1,3), (2,7), (1,2), (1,3), (3,4), (2,3), (1,2), (1,2), (4,6), (1,6), (1,3), (9,10), (1,2),
  (2,5), (1,4), (3,4), (3,6), (1,5), (1,3), (3,4), (2,7), (4,6), (1,2), (2,7), (1,3), (10,11), (3,4), (3,6),
  (2,3), (8,12), (1,4), (5,6), (1,2), (3,6), (4,6), (5,6), (1,6), (1,5), (1,6), (2,8), (9,10), (5,8), (1,2),
  (1,9), (2,5), (1,3), (1,4), (1,7), (3,4), (5,7), (3,6), (2,3), (1,5), (4,11), (1,6), (3,11), (3,4), (1,2),
  (2,7), (1,5), (4,6), (4,8), (2,7), (1,9), (2,7), (4,7), (1,3), (3,6), (10,11), (9,10), (4,6), (14,17), (3,6),
  (1,7), (2,3), (2,5), (8,12), (2,7), (1,4), (11,19), (5,6), (3,6), (1,2), (5,9), (3,6), (3,10), (4,6), (1,5),
  (5,6), (6,8), (1,6), (3,5), (1,5), (3,4), (1,6), (9,12), (2,8), (1,5), (9,10), (1,10), (5,8), (3,6), (1,2),
  (2,9), (1,9), (6,8), (3,6), (5,10), (1,3), (2,8), (1,8), (10,11), (1,7), (1,11), (3,4), (2,8), (5,7), (5,8),
  (1,7), (4,5), (2,3), (3,18), (3,6), (8,12), (4,11), (4,6), (1,6), (8,14), (3,11), (5,6), (3,4), (1,11), (1,2)
]
private def wits1 : List (ℕ × ℕ) :=
[
  (3,17), (2,7), (3,6), (1,5), (2,5), (4,6), (2,9), (4,8), (5,6), (1,8), (1,5), (1,9), (5,14), (2,7), (1,5),
  (4,7), (8,10), (1,6), (7,10), (3,6), (3,9), (10,11), (18,27), (9,10), (3,6), (4,6), (5,8), (14,17), (1,14), (3,6),
  (2,4), (1,7), (1,9), (1,4), (1,10), (2,5), (3,6), (8,12), (1,6), (2,7), (6,7), (1,4), (11,12), (11,19), (1,10),
  (2,8), (1,7), (3,6), (8,16), (1,2), (6,11), (5,9), (1,13), (3,6), (2,7), (3,10), (4,5), (4,6), (2,7), (1,5),
  (14,15), (4,9), (4,11), (6,8), (8,16), (1,6), (3,6), (3,5), (3,11), (3,6), (1,7), (3,4), (15,23), (1,6), (3,6),
  (9,12), (2,3), (2,8), (2,15), (1,5), (1,5), (8,14), (6,23), (1,10), (8,12), (7,12), (4,8), (3,6), (23,25), (1,8),
  (1,10), (2,9), (1,18), (1,9), (2,8), (6,8), (8,13), (7,8), (10,14), (5,10), (1,3), (1,3), (1,5), (2,8), (3,6),
  (1,8), (19,34), (10,11), (5,6), (1,7), (9,10), (1,11), (1,6), (4,6), (8,12), (2,8), (14,17), (6,11), (13,22), (5,8),
  (4,16), (4,8), (1,10), (4,5), (3,6), (2,3), (11,20), (3,18), (3,6), (1,7), (2,12), (8,12), (2,11), (4,11), (2,8),
  (4,6), (13,15), (1,6), (4,13), (8,14), (1,30), (3,11), (4,28), (5,6), (5,8), (1,10), (5,8), (1,11), (4,6), (1,2)
]
private def wits2 : List (ℕ × ℕ) :=
[
  (10,11), (3,17), (5,9), (2,7), (3,11), (3,6), (5,23), (3,6), (3,10), (2,5), (4,10), (4,6), (2,9), (2,9), (3,6),
  (4,8), (8,9), (5,6), (9,10), (1,8), (6,8), (1,5), (8,13), (1,9), (7,14), (5,14), (3,5), (2,7), (6,13), (1,5),
  (6,19), (4,7), (1,10), (8,10), (5,7), (1,6), (19,22), (7,10), (9,12), (3,6), (3,6), (3,9), (6,11), (8,16), (1,5),
  (18,27), (13,22), (9,10), (5,11), (3,6), (10,21), (4,6), (5,8), (5,8), (10,16), (14,19), (3,6), (1,14), (4,10), (3,9),
  (7,13), (2,4), (2,9), (1,7), (3,11), (1,9), (8,19), (1,4), (12,17), (1,10), (5,6), (3,6), (4,5), (3,6), (5,10),
  (8,12), (7,21), (1,6), (15,27), (2,7), (2,8), (6,7), (7,9), (1,8), (1,5), (11,12), (9,17), (11,19), (5,12), (1,10),
  (1,7), (2,8), (1,11), (1,7), (22,23), (3,6), (16,36), (8,16), (2,8), (8,10), (4,8), (6,11), (3,20), (9,11), (9,18),
  (1,13), (3,4), (4,8), (2,7), (2,7), (4,5), (3,10), (7,12), (4,5), (10,14), (4,6), (3,18), (2,7), (15,19), (3,6),
  (22,23), (14,15), (1,15), (8,12), (3,6), (4,11), (3,11), (6,8), (4,6), (8,16), (3,4), (1,6), (6,37), (3,6), (8,14),
  (4,6), (7,8), (3,11), (1,5), (2,7), (1,15), (1,7), (7,11), (3,4), (14,17), (15,23), (1,11), (1,12), (1,14), (3,6)
]
private def wits3 : List (ℕ × ℕ) :=
[
  (2,7), (9,12), (3,17), (2,3), (1,7), (2,8), (22,23), (2,15), (5,26), (1,7), (3,10), (1,5), (12,19), (8,14), (2,5),
  (6,23), (15,29), (1,10), (5,7), (8,12), (2,9), (7,12), (9,17), (4,8), (7,14), (3,6), (1,21), (23,25), (7,15), (1,8),
  (1,10), (1,10), (1,5), (2,9), (1,30), (1,18), (7,22), (3,11), (5,14), (2,8), (1,4), (6,8), (13,15), (8,13), (3,6),
  (2,15), (7,13), (10,14), (2,4), (16,20), (8,10), (1,3), (2,8), (1,6), (9,11), (1,5), (5,16), (2,8), (32,34), (3,6),
  (3,11), (1,8), (1,15), (19,34), (19,24), (10,11), (11,19), (5,6), (18,27), (1,7), (9,11), (9,10), (19,26), (1,11), (3,6),
  (1,6), (3,6), (4,6), (10,15), (8,12), (5,8), (2,8), (14,21), (14,17), (2,12), (10,14), (1,14), (13,22), (7,10), (6,9),
  (3,28), (4,16), (2,4), (4,8), (3,11), (1,10), (27,34), (4,14), (1,9), (3,6), (8,14), (1,4), (22,23), (11,20), (1,10),
  (3,18), (3,29), (3,6), (10,11), (1,10), (3,6), (2,12), (16,20), (8,12), (10,19), (2,11), (1,18), (10,16), (9,35), (2,8),
  (24,27), (4,6), (15,21), (13,15), (5,8), (4,8), (23,26), (4,13), (11,12), (8,14), (10,14), (1,30), (1,11), (3,11), (1,10),
  (4,28), (7,15), (2,8), (7,8), (5,8), (2,14), (1,10), (8,12), (5,8), (3,6), (1,11), (8,16), (4,6), (10,34), (1,2)
]
private def wits4 : List (ℕ × ℕ) :=
[
  (3,23), (10,11), (2,16), (31,32), (24,29), (5,9), (3,7), (8,14), (1,15), (3,11), (11,33), (3,6), (17,19), (5,23), (8,16),
  (7,10), (1,23), (3,10), (4,21), (3,6), (1,6), (4,10), (14,17), (4,6), (27,38), (2,9), (9,17), (2,9), (4,15), (3,6),
  (3,16), (4,8), (14,15), (8,9), (2,8), (4,9), (7,10), (9,10), (7,13), (1,8), (3,52), (6,8), (19,34), (1,6), (8,16),
  (8,13), (6,29), (4,14), (5,8), (7,14), (3,6), (18,33), (4,13), (3,5), (8,19), (2,7), (6,22), (6,13), (6,19), (3,6),
  (2,13), (6,19), (3,20), (4,7), (2,8), (1,10), (9,10), (8,10), (15,23), (5,7), (16,31), (1,6), (5,31), (19,22), (5,8),
  (7,10), (17,36), (9,12), (11,19), (1,7), (2,3), (3,6), (3,14), (3,9), (5,14), (6,11), (2,15), (8,16), (1,11), (1,5),
  (24,44), (18,27), (3,6), (13,22), (3,18), (8,14), (5,9), (5,11), (6,23), (3,6), (3,11), (10,21), (7,13), (1,8), (8,12),
  (5,8), (5,11), (14,16), (18,20), (10,16), (4,8), (15,20), (7,8), (3,6), (7,10), (1,14), (23,25), (4,10), (5,26), (3,9),
  (3,10), (7,13), (1,10), (2,4), (16,20), (2,9), (15,17), (1,7), (14,20), (3,11), (16,21), (1,9), (6,8), (8,19), (2,8),
  (1,4), (15,21), (12,17), (13,27), (1,10), (21,29), (5,6), (5,28), (2,15), (11,22), (4,5), (3,17), (3,6), (10,11), (5,10)
]
private def wits5 : List (ℕ × ℕ) :=
[
  (24,65), (8,12), (1,3), (7,21), (7,34), (1,6), (6,16), (15,27), (1,5), (2,7), (27,49), (2,8), (3,5), (6,7), (3,6),
  (7,9), (10,21), (1,8), (40,43), (1,5), (10,40), (11,12), (31,36), (9,17), (3,6), (11,19), (5,6), (5,12), (2,7), (1,10),
  (10,17), (1,7), (1,15), (1,21), (7,10), (1,11), (14,39), (1,7), (1,6), (22,23), (10,19), (10,12), (32,37), (16,36), (8,12),
  (8,16), (6,9), (2,8), (3,21), (12,14), (6,22), (4,8), (5,19), (6,11), (1,5), (3,20), (14,24), (9,11), (2,5), (9,18),
  (31,40), (1,15), (4,16), (3,4), (5,14), (4,8), (9,17), (2,7), (1,10), (2,7), (7,31), (4,5), (3,32), (5,13), (3,6),
  (7,12), (13,25), (1,6), (27,40), (10,14), (11,20), (1,14), (8,22), (3,18), (8,10), (2,7), (34,36), (15,19), (18,21), (2,8),
  (42,62), (22,23), (2,12), (14,15), (7,10), (1,15), (12,26), (8,12), (2,11), (3,6), (5,6), (4,11), (16,24), (3,11), (3,9),
  (6,8), (3,29), (4,6), (24,47), (8,16), (12,17), (3,4), (2,27), (1,6), (24,30), (6,37), (16,21), (3,6), (14,32), (8,14),
  (10,14), (4,6), (1,30), (7,8), (5,10), (3,11), (9,16), (1,5), (29,39), (2,7), (7,9), (1,15), (18,20), (1,7), (5,8),
  (7,11), (4,13), (1,10), (2,8), (14,17), (4,20), (15,23), (1,15), (1,11), (1,14), (1,12), (4,6), (1,14), (18,25), (3,6)
]
private def wits6 : List (ℕ × ℕ) :=
[
  (13,15), (2,7), (10,11), (8,21), (10,20), (3,17), (46,47), (2,3), (10,18), (1,7), (13,22), (3,9), (8,29), (22,23), (3,11),
  (2,15), (1,11), (5,26), (9,13), (1,7), (5,23), (3,10), (23,26), (3,6), (12,19), (12,19), (3,10), (8,14), (3,17), (2,5),
  (2,8), (6,23), (4,10), (15,29), (3,6), (1,10), (24,28), (5,7), (2,9), (8,12), (35,48), (2,9), (6,8), (14,16), (1,15),
  (9,17), (12,35), (4,8), (20,27), (7,14), (8,9), (1,7), (28,31), (1,21), (30,35), (8,26), (9,10), (7,15), (5,14), (1,8),
  (2,5), (1,10), (6,21), (1,10), (12,34), (1,5), (41,42), (4,15), (2,14), (1,30), (10,16), (1,18), (3,18), (7,22), (11,21),
  (16,20), (5,32), (5,14), (15,20), (2,8), (6,10), (1,4), (15,25), (6,8), (1,7), (13,15), (1,15), (7,14), (10,11), (3,6),
  (6,7), (2,15), (5,22), (7,13), (8,16), (10,14), (4,13), (2,4), (4,23), (16,20), (7,10), (8,10), (13,15), (1,3), (6,11),
  (2,8), (26,30), (1,6), (44,46), (9,11), (35,36), (4,6), (45,52), (5,16), (1,15), (2,8), (9,12), (32,34), (51,54), (3,6),
  (25,38), (3,11), (3,6), (1,16), (14,27), (1,15), (14,22), (19,34), (6,11), (19,24), (17,29), (8,16), (20,32), (11,19), (5,8),
  (1,10), (16,20), (18,27), (28,50), (1,10), (41,44), (9,11), (1,11), (9,10), (2,7), (19,26), (5,11), (2,22), (27,28), (3,6)
]
private def wits7 : List (ℕ × ℕ) :=
[
  (29,30), (1,6), (27,30), (3,6), (14,15), (4,6), (3,17), (10,15), (5,8), (8,12), (12,16), (5,8), (2,15), (2,8), (10,16),
  (14,21), (11,19), (15,20), (14,23), (2,12), (3,6), (10,14), (2,16), (1,14), (5,29), (14,24), (4,10), (7,10), (10,14), (1,15),
  (8,12), (3,28), (7,13), (4,16), (3,6), (2,4), (8,20), (4,8), (15,30), (3,11), (17,32), (1,10), (17,40), (27,34), (3,11),
  (4,14), (7,18), (1,9), (7,10), (3,6), (6,27), (8,14), (33,41), (1,4), (1,7), (22,23), (24,30), (11,20), (47,62), (1,10),
  (5,11), (26,31), (5,6), (3,29), (15,47), (3,6), (9,22), (10,11), (4,5), (1,12), (3,17), (3,6), (3,10), (2,12), (2,25),
  (16,20), (5,6), (8,12), (23,30), (10,19), (20,27), (2,11), (19,24), (1,18), (11,18), (10,16), (15,27), (9,35), (5,26), (2,8),
  (5,14), (24,27), (19,28), (4,6), (2,15), (15,21), (16,28), (14,21), (14,18), (5,8), (6,19), (1,12), (8,66), (23,26), (1,5),
  (16,21), (15,20), (11,12), (1,18), (8,14), (6,27), (10,14), (3,16), (1,30), (6,23), (1,11), (5,12), (6,22), (7,11), (1,10),
  (11,19), (4,28), (4,8), (7,15), (27,38), (2,8), (2,12), (7,8), (15,27), (7,12), (31,42), (2,14), (7,10), (6,12), (22,23),
  (8,12), (10,22), (6,15), (13,15), (3,6), (16,36), (1,22), (7,30), (8,16), (16,30), (4,6), (7,13), (10,34), (4,6), (8,10)
]
private def wits8 : List (ℕ × ℕ) :=
[
  (11,26), (3,23), (4,8), (10,11), (1,10), (2,16), (32,35), (31,32), (3,20), (24,29), (18,27), (9,11), (21,23), (3,7), (14,20),
  (8,14), (39,54), (1,15), (5,6), (3,11), (3,4), (11,33), (34,37), (4,8), (17,24), (17,19), (2,15), (16,30), (43,56), (8,16),
  (2,17), (10,12), (4,5), (1,23), (7,14), (3,10), (12,29), (4,21), (3,17), (7,8), (18,29), (1,6), (9,12), (4,10), (10,14),
  (14,17), (13,32), (4,6), (8,20), (27,38), (3,18), (2,9), (1,14), (9,17), (5,15), (7,10), (8,21), (4,15), (1,23), (3,6),
  (24,36), (3,16), (22,23), (4,8), (1,5), (14,15), (6,12), (8,9), (1,15), (2,8), (17,28), (8,12), (7,26), (7,10), (3,6),
  (9,10), (1,33), (7,13), (24,31), (1,8), (3,11), (3,52), (11,25), (6,8), (19,34), (19,34), (9,12), (1,6), (3,32), (8,16),
  (13,27), (2,14), (3,4), (6,29), (1,10), (4,14), (13,15), (5,8), (11,46), (7,14), (6,9), (3,6), (39,53), (18,33), (8,14),
  (4,13), (3,26), (4,6), (3,6), (8,19), (8,14), (6,8), (14,29), (6,22), (5,30), (1,15), (1,5), (6,19), (3,53), (1,8),
  (9,25), (2,13), (1,15), (6,19), (11,21), (3,20), (5,9), (10,14), (6,12), (2,8), (3,46), (1,10), (9,17), (9,10), (14,17),
  (8,10), (6,7), (15,23), (38,45), (6,11), (1,22), (16,31), (4,8), (1,12), (13,22), (5,31), (1,14), (19,22), (7,13), (5,8)
]
private def wits9 : List (ℕ × ℕ) :=
[
  (11,12), (7,10), (12,17), (17,36), (12,29), (9,12), (5,8), (11,19), (3,17), (16,20), (3,46), (2,3), (1,15), (3,6), (1,10),
  (3,14), (8,10), (3,9), (15,30), (5,14), (22,23), (6,11), (13,36), (2,15), (15,30), (8,16), (5,26), (1,11), (1,7), (1,8),
  (31,36), (24,44), (3,10), (18,27), (7,24), (3,6), (8,26), (43,48), (15,20), (3,18), (10,11), (8,14), (20,31), (5,9), (3,6),
  (10,22), (9,26), (6,23), (8,27), (7,12), (15,29), (3,11), (1,9), (10,21), (2,12), (7,13), (6,11), (1,8), (4,42), (8,12),
  (8,28), (7,18), (9,17), (5,11), (9,18), (14,16), (4,6), (18,20), (9,17), (10,16), (1,15), (4,8), (1,13), (6,22), (14,27),
  (7,8), (41,44), (3,6), (13,17), (7,10), (42,45), (1,14), (18,28), (23,25), (12,17), (4,10), (14,30), (5,26), (2,28), (1,12),
  (1,11), (3,10), (1,10), (4,16), (17,30), (1,10), (10,37), (2,4), (1,6), (16,20), (9,44), (2,9), (18,37), (15,17), (1,30),
  (1,10), (14,16), (14,20), (5,32), (3,11), (22,32), (16,21), (13,14), (3,11), (4,28), (6,8), (5,14), (8,19), (9,12), (2,8),
  (21,47), (1,4), (1,4), (15,21), (5,8), (4,26), (14,15), (13,27), (16,20), (1,10), (13,52), (21,29), (12,18), (1,11), (5,8),
  (5,28), (8,27), (2,15), (2,22), (11,22), (7,13), (3,9), (34,40), (3,17), (1,7), (4,15), (2,4), (10,11), (11,19), (16,20)
]
private def wits10 : List (ℕ × ℕ) :=
[
  (22,32), (24,65), (25,29), (8,12), (1,19), (1,3), (31,39), (7,21), (2,8), (7,34), (17,62), (1,6), (14,17), (6,16), (9,11),
  (15,27), (4,30), (1,5), (8,23), (2,7), (15,30), (27,49), (21,36), (2,8), (11,13), (3,5), (32,34), (6,7), (22,35), (3,6),
  (27,31), (7,9), (3,11), (10,21), (16,30), (1,8), (13,15), (40,43), (1,18), (3,6), (5,7), (10,40), (30,40), (12,34), (3,26),
  (31,36), (1,7), (18,21), (17,23), (3,6), (3,21), (1,30), (27,43), (5,6), (2,25), (16,33), (18,27), (2,7), (3,42), (1,10),
  (33,34), (10,17), (9,11), (1,7), (15,17), (1,15), (31,32), (1,21), (3,32), (7,10), (23,27), (1,11), (12,26), (14,39), (3,6),
  (1,7), (2,13), (1,6), (24,41), (22,23), (3,6), (10,19), (30,57), (10,12), (15,32), (32,37), (10,15), (16,36), (11,12), (8,12),
  (8,21), (8,16), (5,8), (6,9), (6,23), (2,8), (36,47), (3,21), (14,21), (12,14), (8,23), (6,22), (25,37), (4,8), (2,12),
  (5,19), (4,59), (10,14), (45,52), (1,5), (17,30), (3,20), (38,64), (14,24), (2,14), (6,21), (5,11), (2,5), (2,25), (9,18),
  (16,37), (31,40), (4,46), (1,15), (2,25), (4,16), (11,38), (3,4), (6,12), (5,14), (26,27), (4,8), (4,11), (9,17), (3,11),
  (2,7), (2,16), (1,10), (1,11), (2,7), (27,34), (7,31), (11,21), (4,14), (6,13), (3,32), (1,9), (15,18), (19,53), (3,6)
]
private def wits11 : List (ℕ × ℕ) :=
[
  (9,26), (7,12), (8,14), (13,25), (14,25), (1,6), (25,37), (27,40), (22,23), (10,14), (36,42), (11,20), (12,49), (21,22), (1,10),
  (8,22), (27,28), (3,18), (44,46), (8,10), (3,29), (2,7), (23,25), (34,36), (6,39), (15,19), (10,11), (18,21), (5,17), (1,10),
  (36,62), (42,62), (3,6), (22,23), (35,36), (2,12), (1,10), (14,15), (16,20), (7,10), (39,41), (1,15), (42,61), (12,26), (25,30),
  (8,12), (36,46), (2,11), (34,57), (3,6), (1,18), (5,6), (1,11), (10,16), (3,6), (16,24), (9,35), (3,11), (13,30), (3,9),
  (13,15), (6,8), (24,27), (3,29), (6,11), (4,6), (5,9), (24,47), (15,21), (8,16), (29,33), (12,17), (11,31), (3,4), (5,8),
  (2,27), (2,9), (4,14), (7,14), (24,30), (23,26), (11,46), (27,53), (16,21), (13,22), (6,20), (12,34), (14,32), (3,23), (8,14),
  (16,24), (10,14), (10,14), (4,6), (16,40), (1,30), (4,38), (7,8), (1,11), (5,10), (11,12), (3,11), (20,42), (9,16), (15,27),
  (2,10), (1,3), (29,39), (43,58), (1,8), (2,40), (7,9), (8,16), (1,15), (5,8), (18,20), (9,17), (1,7), (16,20), (5,8),
  (1,5), (7,11), (3,21), (4,13), (7,19), (1,10), (11,37), (2,8), (8,12), (14,19), (28,29), (4,20), (33,50), (15,23), (3,6),
  (1,15), (24,27), (1,11), (23,64), (1,14), (21,34), (1,12), (42,43), (4,6), (3,13), (1,14), (10,34), (18,25), (19,34), (21,22)
]
private def wits12 : List (ℕ × ℕ) :=
[
  (16,26), (13,15), (3,23), (2,7), (16,25), (10,11), (17,24), (8,21), (5,26), (10,20), (1,31), (26,36), (5,6), (46,47), (24,29),
  (12,18), (4,8), (10,18), (6,21), (1,7), (6,14), (13,22), (22,46), (8,14), (15,24), (8,29), (1,15), (22,23), (14,16), (3,11),
  (60,77), (2,15), (11,33), (1,11), (8,19), (18,27), (13,48), (9,13), (25,26), (1,8), (1,6), (5,23), (39,50), (3,10), (12,17),
  (23,26), (5,49), (10,12), (59,77), (12,19), (1,23), (12,19), (40,51), (3,10), (10,14), (8,14), (4,21), (3,17), (7,10), (3,6),
  (6,32), (2,8), (1,9), (6,23), (3,9), (4,10), (47,68), (9,42), (14,17), (3,6), (12,18), (1,10), (37,54), (24,28), (27,38),
  (6,11), (26,62), (2,9), (9,11), (8,12), (9,17), (35,48), (14,24), (2,9), (20,27), (6,8), (4,15), (14,16), (2,11), (1,15),
  (10,24), (1,19), (3,16), (12,35), (15,27), (4,8), (4,16), (20,27), (22,33), (7,14), (15,38), (8,9), (31,36), (6,20), (2,8),
  (28,31), (21,55), (1,21), (4,7), (30,35), (6,17), (8,26), (29,30), (9,10), (9,31), (7,15), (10,17), (5,14), (6,21), (1,8),
  (18,27), (2,5), (27,56), (1,10), (3,6), (6,21), (11,49), (1,10), (10,60), (12,34), (56,68), (1,6), (16,29), (41,42), (18,21),
  (12,26), (1,11), (2,14), (11,20), (1,30), (6,29), (10,16), (2,16), (1,18), (5,12), (3,18), (5,8), (7,22), (30,54), (11,21)
]
private def wits13 : List (ℕ × ℕ) :=
[
  (42,73), (16,20), (3,6), (5,32), (1,7), (18,33), (15,18), (15,20), (36,41), (2,8), (5,6), (6,10), (29,39), (1,4), (15,27),
  (15,25), (10,15), (6,8), (4,15), (1,7), (15,24), (16,20), (16,56), (1,15), (1,25), (7,14), (22,36), (10,11), (9,10), (3,6),
  (43,46), (6,7), (2,32), (14,16), (16,36), (5,22), (33,49), (7,19), (2,25), (8,16), (2,9), (10,14), (29,82), (4,13), (2,8),
  (2,4), (8,13), (4,23), (7,19), (16,20), (9,10), (7,10), (49,61), (8,10), (11,46), (13,15), (33,34), (2,6), (31,38), (6,11),
  (3,27), (2,8), (8,40), (26,30), (11,21), (1,6), (45,50), (44,46), (32,40), (9,11), (8,47), (35,36), (17,30), (4,6), (9,18),
  (45,52), (31,56), (15,30), (38,43), (1,15), (17,36), (6,35), (6,21), (9,12), (5,19), (32,34), (1,30), (51,54), (19,26), (2,14),
  (7,10), (25,38), (12,18), (3,11), (2,7), (3,6), (14,17), (1,16), (3,14), (14,27), (45,47), (1,15), (16,17), (14,22), (5,14),
  (10,40), (4,15), (6,11), (39,52), (19,24), (17,42), (17,29), (23,39), (8,16), (7,12), (20,32), (1,11), (11,19), (13,23), (5,8),
  (13,44), (1,10), (24,44), (16,20), (8,29), (18,27), (9,28), (28,50), (6,15), (1,14), (13,21), (41,44), (16,67), (9,11), (3,18),
  (1,11), (1,56), (8,14), (33,52), (2,7), (5,9), (19,26), (1,7), (5,11), (15,19), (15,27), (19,28), (27,28), (21,22), (3,6)
]
private def wits14 : List (ℕ × ℕ) :=
[
  (15,21), (29,30), (3,11), (1,6), (22,23), (27,30), (1,19), (3,6), (7,13), (14,15), (4,34), (1,8), (20,24), (3,17), (1,15),
  (10,15), (20,27), (5,8), (21,35), (8,12), (5,11), (12,16), (27,53), (10,21), (16,20), (2,15), (18,20), (4,16), (20,27), (10,16),
  (11,24), (14,21), (14,23), (11,19), (3,11), (15,20), (27,48), (14,23), (9,14), (2,12), (2,28), (3,6), (9,15), (20,28), (15,20),
  (2,16), (6,28), (1,14), (30,34), (5,29), (8,26), (14,24), (21,26), (4,10), (15,20), (7,10), (5,26), (10,14), (9,26), (14,20),
  (46,62), (8,12), (3,10), (3,28), (11,46), (7,13), (4,15), (4,16), (1,10), (3,6), (7,11), (2,4), (13,15), (8,20), (16,20),
  (16,20), (2,25), (15,30), (2,51), (3,11), (15,17), (17,32), (10,43), (1,10), (7,8), (17,40), (1,54), (27,34), (9,41), (3,11),
  (15,17), (4,14), (16,21), (7,18), (1,5), (1,9), (5,59), (7,10), (6,8), (7,12), (16,17), (6,27), (11,23), (8,14), (1,15),
  (33,41), (58,73), (1,4), (1,15), (1,7), (15,21), (22,23), (7,23), (24,30), (10,25), (7,24), (26,54), (47,62), (14,28), (1,10),
  (22,45), (5,11), (27,30), (26,31), (14,19), (5,6), (29,34), (2,30), (41,78), (15,47), (11,19), (8,23), (20,30), (9,22), (11,22),
  (10,11), (13,29), (4,5), (5,69), (1,12), (24,27), (3,17), (52,56), (3,6), (1,14), (3,10), (10,11), (2,12), (28,33), (2,25)
]

set_option maxRecDepth 4000 in
private theorem wits0_ok : checkWit 1 wits0 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits0_len : wits0.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits1_ok : checkWit 151 wits1 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits1_len : wits1.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits2_ok : checkWit 301 wits2 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits2_len : wits2.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits3_ok : checkWit 451 wits3 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits3_len : wits3.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits4_ok : checkWit 601 wits4 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits4_len : wits4.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits5_ok : checkWit 751 wits5 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits5_len : wits5.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits6_ok : checkWit 901 wits6 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits6_len : wits6.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits7_ok : checkWit 1051 wits7 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits7_len : wits7.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits8_ok : checkWit 1201 wits8 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits8_len : wits8.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits9_ok : checkWit 1351 wits9 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits9_len : wits9.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits10_ok : checkWit 1501 wits10 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits10_len : wits10.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits11_ok : checkWit 1651 wits11 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits11_len : wits11.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits12_ok : checkWit 1801 wits12 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits12_len : wits12.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits13_ok : checkWit 1951 wits13 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits13_len : wits13.length = 150 := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits14_ok : checkWit 2101 wits14 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem wits14_len : wits14.length = 150 := by decide +kernel

lemma not_separates_lt {n d : ℕ} (hn100 : n ≤ 100) (hd0 : 0 < d) (hd : d < mAt n) :
    ¬ Separates n d := by
  have hd2251 : d < 2251 := lt_of_lt_of_le hd (mAt_le_2251_of_le100 ⟨n, by omega⟩)
  have hex : ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 100 ∧ mAt (j - 1) ≤ d ∧
      cNat i % d = cNat j % d := by
    by_cases c0 : d < 151
    · exact checkWit_sound wits0_ok (by omega) (by rw [wits0_len]; omega)
    by_cases c1 : d < 301
    · exact checkWit_sound wits1_ok (by omega) (by rw [wits1_len]; omega)
    by_cases c2 : d < 451
    · exact checkWit_sound wits2_ok (by omega) (by rw [wits2_len]; omega)
    by_cases c3 : d < 601
    · exact checkWit_sound wits3_ok (by omega) (by rw [wits3_len]; omega)
    by_cases c4 : d < 751
    · exact checkWit_sound wits4_ok (by omega) (by rw [wits4_len]; omega)
    by_cases c5 : d < 901
    · exact checkWit_sound wits5_ok (by omega) (by rw [wits5_len]; omega)
    by_cases c6 : d < 1051
    · exact checkWit_sound wits6_ok (by omega) (by rw [wits6_len]; omega)
    by_cases c7 : d < 1201
    · exact checkWit_sound wits7_ok (by omega) (by rw [wits7_len]; omega)
    by_cases c8 : d < 1351
    · exact checkWit_sound wits8_ok (by omega) (by rw [wits8_len]; omega)
    by_cases c9 : d < 1501
    · exact checkWit_sound wits9_ok (by omega) (by rw [wits9_len]; omega)
    by_cases c10 : d < 1651
    · exact checkWit_sound wits10_ok (by omega) (by rw [wits10_len]; omega)
    by_cases c11 : d < 1801
    · exact checkWit_sound wits11_ok (by omega) (by rw [wits11_len]; omega)
    by_cases c12 : d < 1951
    · exact checkWit_sound wits12_ok (by omega) (by rw [wits12_len]; omega)
    by_cases c13 : d < 2101
    · exact checkWit_sound wits13_ok (by omega) (by rw [wits13_len]; omega)
    exact checkWit_sound wits14_ok (by omega) (by rw [wits14_len]; omega)
  obtain ⟨i, j, hi, hij, hj100, hmle, hmod⟩ := hex
  have hjn : j ≤ n := by
    by_contra hlt
    have hge : n ≤ j - 1 := by omega
    have := mAt_mono_le100 hge (by omega)
    omega
  intro hsep
  apply hsep.2 i j hi hij hjn
  rw [c_eq_cNat hi (by omega), c_eq_cNat (by omega) hj100]
  exact_mod_cast hmod

end A392667Proof

theorem OMA.solution : OMA.R_oeis_a392667_R1.H1 := by
  intro n h1 h100 hne1 hne37
  refine ⟨A392667Proof.mAt n, ⟨A392667Proof.separates_mAt h1 h100 hne1 hne37, ?_⟩,
    A392667Proof.mAt_prime h1 h100 hne1 hne37⟩
  intro d hd
  by_contra hlt
  exact A392667Proof.not_separates_lt h100 hd.1 (Nat.lt_of_not_ge hlt) hd
