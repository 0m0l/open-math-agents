import OMAReductions.R_oeis_a088104_R1

namespace OMA.A088104Cert

def powAux (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let r := powAux m a fuel (e / 2)
      if e % 2 = 0 then r * r % m else r * r * a % m

def mpow (m a e : ℕ) : ℕ := powAux m a 400 e

lemma powAux_cast (m a fuel e : ℕ) (he : e < 2 ^ fuel) :
    (powAux m a fuel e : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have hz : e = 0 := by simpa using he
    simp [powAux, hz]
  | succ fuel ih =>
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    rw [powAux]
    split_ifs with hz hr
    · simp [hz]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ hhalf]
      have ee : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [ee, pow_add]
    · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ hhalf]
      have ee : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [ee, pow_succ, pow_add]

lemma mpow_cast (m a e : ℕ) (he : e < 2 ^ 400) :
    (mpow m a e : ZMod m) = (a : ZMod m) ^ e :=
  powAux_cast m a 400 e he

lemma mpow_lt (m a e : ℕ) (hm : 0 < m) : mpow m a e < m := by
  unfold mpow
  rw [powAux]
  split_ifs <;> exact Nat.mod_lt _ hm

lemma prime_cert (c k a : ℕ) (hc : 0 < c) (hbound : c * 2 ^ k < 2 ^ 400)
    (ha : mpow (c * 2 ^ k + 1) a (c * 2 ^ k) = 1)
    (h2 : k ≠ 0 → mpow (c * 2 ^ k + 1) a ((c * 2 ^ k) / 2) ≠ 1)
    (hq : ∀ q ∈ c.primeFactorsList,
      mpow (c * 2 ^ k + 1) a ((c * 2 ^ k) / q) ≠ 1) :
    (c * 2 ^ k + 1).Prime := by
  let p := c * 2 ^ k + 1
  have hp : 1 < p := by
    have hm : 0 < c * 2 ^ k := Nat.mul_pos hc (pow_pos (by decide) k)
    dsimp [p]
    omega
  apply lucas_primality p (a : ZMod p)
  · simpa [p] using (mpow_cast p a (c * 2 ^ k) hbound).symm.trans (by rw [ha]; simp)
  · intro q hprime hd
    have hne : mpow p a ((p - 1) / q) ≠ 1 := by
      have hd' : q ∣ c * 2 ^ k := by simpa [p] using hd
      rcases hprime.dvd_mul.mp hd' with hdc | hdk
      · exact hq q ((Nat.mem_primeFactorsList hc.ne').mpr ⟨hprime, hdc⟩)
      · have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp
          (hprime.dvd_of_dvd_pow hdk)
        subst q
        have hk : k ≠ 0 := by
          intro hk
          simp [hk] at hdk
        exact h2 hk
    intro hcontra
    have hm : (mpow p a ((p - 1) / q) : ZMod p) = 1 :=
      (mpow_cast p a ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _)
        (by simpa [p] using hbound))).trans hcontra
    have hh := congrArg ZMod.val hm
    simp only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] at hh
    rw [Nat.mod_eq_of_lt (mpow_lt p a _ (by omega)), Nat.mod_eq_of_lt hp] at hh
    exact hne hh

def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (Nat.sqrt n - 1)).all
    (fun k => n % (k + 2) != 0)

lemma smallPrime_spec (n : ℕ) : smallPrime n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt]
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne]
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨h, ?_⟩
    intro d hd hdn hdiv
    have hm := hs (d - 2) (by omega)
    have he : d - 2 + 2 = d := by omega
    rw [he] at hm
    exact hm (Nat.mod_eq_zero_of_dvd hdiv)
  · rintro ⟨h, hs⟩
    refine ⟨h, ?_⟩
    intro k hk hm
    exact hs (k + 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hm)

def primeCount (p : ℕ) : ℕ := (List.range p).countP smallPrime

lemma primeCount_eq (p : ℕ) : primeCount p = Nat.count Nat.Prime p := by
  unfold primeCount Nat.count
  apply List.countP_congr
  intro q hq
  simpa only [decide_eq_true_eq] using smallPrime_spec q


abbrev Row := ℕ × ℕ × ℕ × ℕ × List ℕ

def rowCheck (n : ℕ) (r : Row) : Bool :=
  let (p, c, k, a, fs) := r
  let v := c * 2 ^ k + 1
  let d := 10 ^ (n - (Nat.digits 10 p).length)
  decide (smallPrime p = true ∧ primeCount p = n - 1 ∧ 0 < c ∧
    fs.prod = c ∧ c * 2 ^ k < 2 ^ 400 ∧
    p * d ≤ v ∧ v < p * d + d ∧ mpow v a (c * 2 ^ k) = 1 ∧
    (k = 0 ∨ mpow v a ((c * 2 ^ k) / 2) ≠ 1)) &&
  fs.eraseDups.all (fun q => smallPrime q && decide (mpow v a ((c * 2 ^ k) / q) ≠ 1))

lemma row_sound (n : ℕ) (r : Row) (hr : rowCheck n r = true) :
    ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (OMA.S_oeis_a088104.pr n)).length) ∧
      (OMA.S_oeis_a088104.pr n *
        10 ^ (n - (Nat.digits 10 (OMA.S_oeis_a088104.pr n)).length) + t).Prime := by
  rcases r with ⟨p, c, k, a, fs⟩
  dsimp only [rowCheck] at hr
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨hp, hcount, hc, hprod, hbound, hlo, hhi, hpow, htwo⟩ := of_decide_eq_true ha
  have hp' := (smallPrime_spec p).mp hp
  rw [primeCount_eq] at hcount
  have hpr : OMA.S_oeis_a088104.pr n = p := by
    unfold OMA.S_oeis_a088104.pr
    rw [← hcount]
    exact Nat.nth_count hp'
  rw [hpr]
  have hfs : ∀ q ∈ fs, q.Prime ∧
      mpow (c * 2 ^ k + 1) a (c * 2 ^ k / q) ≠ 1 := by
    intro q hq
    have h := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hb q (List.mem_eraseDups.mpr hq))
    exact ⟨(smallPrime_spec q).mp h.1, of_decide_eq_true h.2⟩
  have hperm := Nat.primeFactorsList_unique hprod (fun q hq => (hfs q hq).1)
  have hprime := prime_cert c k a hc hbound hpow (fun hk => htwo.resolve_left hk)
    (fun q hq => (hfs q (hperm.mem_iff.mpr hq)).2)
  refine ⟨c * 2 ^ k + 1 - p * 10 ^ (n - (Nat.digits 10 p).length), by omega, ?_⟩
  rwa [Nat.add_sub_of_le hlo]

def data : List Row := [
  (2, 1, 0, 1, []),
  (3, 36, 0, 2, [2, 2, 3, 3]),
  (5, 508, 0, 2, [2, 2, 127]),
  (7, 7012, 0, 2, [2, 2, 1753]),
  (11, 11056, 0, 3, [2, 2, 2, 2, 691]),
  (13, 130050, 0, 3, [2, 3, 3, 5, 5, 17, 17]),
  (17, 106258, 4, 3, [2, 53129]),
  (19, 148464, 7, 5, [2, 2, 2, 2, 3, 3, 1031]),
  (23, 112316, 11, 3, [2, 2, 43, 653]),
  (29, 177013, 14, 3, [177013]),
  (31, 118270, 18, 3, [2, 5, 11827]),
  (37, 176531, 21, 3, [176531]),
  (41, 122240, 25, 3, [2, 2, 2, 2, 2, 2, 2, 5, 191]),
  (43, 160252, 28, 3, [2, 2, 40063]),
  (47, 109507, 32, 3, [109507]),
  (53, 154400, 35, 3, [2, 2, 2, 2, 2, 5, 5, 193]),
  (59, 107396, 39, 3, [2, 2, 26849]),
  (61, 138715, 42, 6, [5, 27743]),
  (67, 190478, 45, 3, [2, 95239]),
  (71, 126176, 49, 3, [2, 2, 2, 2, 2, 3943]),
  (73, 162121, 52, 3, [223, 727]),
  (79, 109762, 56, 3, [2, 54881]),
  (83, 144134, 59, 3, [2, 19, 3793]),
  (89, 193015, 62, 3, [5, 38603]),
  (97, 131479, 66, 3, [131479]),
  (101, 137029, 66, 3, [137029]),
  (103, 174506, 69, 3, [2, 87253]),
  (107, 113528, 73, 3, [2, 2, 2, 23, 617]),
  (109, 144307, 76, 3, [144307]),
  (113, 186971, 79, 3, [59, 3169]),
  (127, 131501, 83, 3, [131501]),
  (131, 169522, 86, 3, [2, 84761]),
  (137, 110842, 90, 3, [2, 157, 353]),
  (139, 140549, 93, 3, [140549]),
  (149, 188140, 96, 13, [2, 2, 5, 23, 409]),
  (151, 119302, 100, 3, [2, 59651]),
  (157, 155024, 103, 3, [2, 2, 2, 2, 9689]),
  (163, 100467, 107, 5, [3, 3, 3, 61, 61]),
  (167, 128692, 110, 3, [2, 2, 32173]),
  (173, 166679, 113, 3, [166679]),
  (179, 107909, 117, 3, [29, 61, 61]),
  (181, 136222, 120, 3, [2, 68111]),
  (191, 179807, 123, 3, [179807]),
  (193, 113642, 127, 3, [2, 56821]),
  (197, 144757, 130, 3, [144757]),
  (199, 182933, 133, 3, [182933]),
  (211, 121523, 137, 3, [121523]),
  (223, 160036, 140, 3, [2, 2, 40009]),
  (227, 102121, 144, 3, [102121]),
  (229, 128762, 147, 3, [2, 64381]),
  (233, 163314, 150, 10, [2, 3, 3, 43, 211]),
  (239, 104875, 154, 3, [5, 5, 5, 839]),
  (241, 132000, 157, 14, [2, 2, 2, 2, 2, 3, 5, 5, 5, 11]),
  (251, 171868, 160, 3, [2, 2, 42967]),
  (257, 109972, 164, 3, [2, 2, 19, 1447]),
  (263, 140591, 167, 3, [11, 12781]),
  (269, 179857, 170, 3, [37, 4861]),
  (271, 113548, 174, 3, [2, 2, 28387]),
  (277, 144698, 177, 3, [2, 71, 1019]),
  (281, 183421, 180, 3, [7, 26203]),
  (283, 115428, 184, 29, [2, 2, 3, 9619]),
  (293, 149750, 187, 3, [2, 5, 5, 5, 599]),
  (307, 195679, 190, 3, [11, 17789]),
  (311, 123973, 194, 3, [123973]),
  (313, 155921, 197, 3, [155921]),
  (317, 197368, 200, 3, [2, 2, 2, 24671]),
  (331, 128761, 204, 3, [128761]),
  (337, 164202, 207, 13, [2, 3, 27367]),
  (347, 105557, 211, 3, [105557]),
  (349, 132619, 214, 3, [132619]),
  (353, 167648, 217, 3, [2, 2, 2, 2, 2, 13, 13, 31]),
  (359, 106569, 221, 7, [3, 3, 3, 3947]),
  (367, 136273, 224, 3, [136273]),
  (373, 173102, 227, 3, [2, 41, 2111]),
  (379, 109919, 231, 3, [109919]),
  (383, 138769, 234, 3, [151, 919]),
  (389, 176186, 237, 3, [2, 88093]),
  (397, 112544, 241, 3, [2, 2, 2, 2, 2, 3517]),
  (401, 142108, 244, 3, [2, 2, 35527]),
  (409, 181196, 247, 3, [2, 2, 97, 467]),
  (419, 115830, 251, 7, [2, 3, 3, 3, 3, 5, 11, 13]),
  (421, 145684, 254, 3, [2, 2, 7, 11, 11, 43]),
  (431, 186206, 257, 3, [2, 93103]),
  (433, 116936, 261, 3, [2, 2, 2, 47, 311]),
  (439, 148258, 264, 3, [2, 11, 23, 293]),
  (443, 187092, 267, 5, [2, 2, 3, 3, 5197]),
  (449, 118577, 271, 3, [283, 419]),
  (457, 150582, 274, 13, [2, 3, 25097]),
  (461, 190173, 277, 5, [3, 63391]),
  (463, 119360, 281, 3, [2, 2, 2, 2, 2, 2, 5, 373]),
  (467, 300591, 283, 11, [3, 3, 3, 3, 3, 1237]),
  (479, 192752, 287, 3, [2, 2, 2, 2, 7, 1721]),
  (487, 122654, 291, 3, [2, 7, 8761]),
  (491, 308603, 293, 3, [113, 2731]),
  (499, 195995, 297, 3, [5, 39199]),
  (503, 123596, 301, 3, [2, 2, 11, 53, 53]),
  (509, 156288, 304, 13, [2, 2, 2, 2, 2, 2, 2, 3, 11, 37]),
  (521, 200061, 307, 11, [3, 3, 22229]),
  (523, 125384, 311, 3, [2, 2, 2, 7, 2239]),
  (541, 162238, 314, 3, [2, 81119])
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block0 :
    (List.range' 0 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block1 :
    (List.range' 10 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block2 :
    (List.range' 20 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block3 :
    (List.range' 30 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block4 :
    (List.range' 40 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block5 :
    (List.range' 50 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block6 :
    (List.range' 60 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block7 :
    (List.range' 70 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block8 :
    (List.range' 80 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma block9 :
    (List.range' 90 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  decide +kernel

lemma all_blocks (b : ℕ) (hb : b < 10) :
    (List.range' (10 * b) 10).all (fun i => rowCheck (i + 1) (data.getD i (0, 0, 0, 0, []))) = true := by
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9

lemma data_checked (i : ℕ) (hi : i < 100) :
    rowCheck (i + 1) (data.getD i (0, 0, 0, 0, [])) = true := by
  have hb : i / 10 < 10 := by omega
  have hm : i ∈ List.range' (10 * (i / 10)) 10 := by
    rw [List.mem_range'_1]
    omega
  exact List.all_eq_true.mp (all_blocks (i / 10) hb) i hm

end OMA.A088104Cert

theorem OMA.solution : OMA.R_oeis_a088104_R1.H1 := by
  intro n hn hmax
  have hh := OMA.A088104Cert.data_checked (n - 1) (by omega)
  have he : n - 1 + 1 = n := by omega
  rw [he] at hh
  exact OMA.A088104Cert.row_sound n _ hh
