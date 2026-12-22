import OMAReductions.R_oeis_a379654_R1

-- Step oeis-a379654.R1.H1: hypothesis H1 of reduction oeis-a379654.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 10000 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime
-- Method:
-- (1) Computable Ramanujan tau bridge: multiplying by (1 - X^m) on a length-66 coefficient list
--     matches polynomial multiplication up to degree 65 (`polyStep_rep`). Repeating 24 times for
--     m = 1, ..., 65 computes all `|tau k|` for `1 ≤ k ≤ 66` (`tau_natAbs_eq`), since factors with
--     `m > k - 1` leave coefficient `k - 1` unchanged (`P_coeff_eq`).
-- (2) Primality: a bitmask sieve `CC` below `NN = 240100` (adapted from @mkahugu's earlier proofs)
--     certifies small primes (including all `k = 1, 2` witnesses and all prime factors of `n ≤ 10000`).
--     The 5 larger prime factors of `|tau k|` used in certificates are proved prime once via
--     Pocklington's theorem over `CC`.
-- (3) For each `n` in `1..10000`, a witness `k ≤ min(n, 66)` is given in 40 chunks of 250 entries,
--     certified either directly by `CC` or by shared-exponent Pocklington (`checkPockWith`) using
--     a minimal subset of prime factors of `|tau k| * n` whose maximal prime powers exceed `sqrt(p)`.

namespace OMA.A379654R1H1

open OMA.S_oeis_a379654

/-! ### Part 1: Computable bridge for Ramanujan tau (1 ≤ k ≤ 66) -/

/-- One step of multiplying a truncated coefficient list (length 66) by `1 - X^m`. -/
def polyStep (m : ℕ) (cs : List ℤ) : List ℤ :=
  cs.take m ++ List.zipWith (· - ·) (cs.drop m) cs

/-- Tail-recursive iteration of `f`. -/
def rep {α : Type} (f : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => rep f n (f x)

/-- One step of `(1 - X^k)^24` on the degree `0..65` coefficient list. -/
def tauStep (k : ℕ) (cs : List ℤ) : List ℤ := rep (polyStep k) 24 cs

/-- Apply `tauStep` for `k, k + 1, ..., k + n - 1`. -/
def tauSteps : ℕ → ℕ → List ℤ → List ℤ
  | _, 0, cs => cs
  | k, n + 1, cs => tauSteps (k + 1) n (tauStep k cs)

/-- Coefficient list (degrees `0..65`) of `∏_{j=0}^{r-1} (1 - X^(j+1))^24`. -/
def tauPoly : ℕ → List ℤ
  | 0 => 1 :: List.replicate 65 0
  | r + 1 => tauStep (r + 1) (tauPoly r)

lemma tauSteps_eq : ∀ n r, tauSteps (r + 1) n (tauPoly r) = tauPoly (r + n)
  | 0, _ => rfl
  | n + 1, r => by
    simp only [tauSteps]
    change tauSteps ((r + 1) + 1) n (tauPoly (r + 1)) = tauPoly (r + (n + 1))
    rw [tauSteps_eq n (r + 1), Nat.add_assoc, Nat.add_comm 1 n]

def T13 : List ℤ := [
  1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738,
  401856, 1217184, 986584, -6900438, 2697600, 10747508, -7168824, -4680408, -11264088, 17482440,
  17346048, -16611449, 13850832, -87159672, 20411120, 153382722, 19448592, -169855876, -248639616,
  339774996, 199300656, -154163436, -194081568, -112495714, 278499456, -111165024, 765231048,
  -1257053958, -921282936, 2354476492, 1466680056, -1049890338, -6176855552, 2662914168,
  4505076216, -192992887, 1551303168, -3929108472, -1050882032, -6884148102, 10550102736,
  -789126756, -12500358456, 19297799898, 18510439472, -1177494816, -73594079568, -763077532,
  41898316920, 18097525620, 58386817048, -4492630896, -20604732072]

def T26 : List ℤ := [
  1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738,
  401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272,
  21288960, -25499225, 13865712, -73279080, 24647192, 128406078, -29206344, -52873000, -196620216,
  134663160, 165281496, -79306920, 166121664, -186156226, -246986304, -145604856, 394157808,
  303884394, 126243504, 31541348, -904024224, -600512682, -243181440, 2720971344, 181113408,
  -2072546583, 683838552, -1157503176, 821241128, -1292467818, 303587880, 1718598252, 803641368,
  4203837444, -2833214520, -9660498432, -3030481128, 9689894594, 2080549848, 6713575248,
  3090634984, -8428081428, -12375109080]

def T39 : List ℤ := [
  1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738,
  401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272,
  21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840, -52843168, -196706304,
  134722224, 165742416, -80873520, 167282496, -182213314, -255874080, -145589976, 408038400,
  308120466, 101267160, -17120212, -786978696, -548809602, -447497592, 2686887576, 250324872,
  -1698126039, 608038488, -1731407592, 850415456, -1609936290, 1754461872, 2607151752,
  -1365866064, 2569602480, -3133376112, -4984946652, -1758036672, 6888833798, 892654656,
  1974695544, 3282088960, -2819663748, -2929745496]

def T52 : List ℤ := [
  1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738,
  401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272,
  21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840, -52843168, -196706304,
  134722224, 165742416, -80873520, 167282496, -182213314, -255874080, -145589976, 408038400,
  308120442, 101267712, -17125708, -786948864, -548895690, -447438528, 2687348496, 248758272,
  -1696965207, 611981400, -1740295368, 850430336, -1596055698, 1758697944, 2582175408,
  -1414527624, 2686648008, -3081673032, -5189262804, -1792120440, 6958045262, 1267075200,
  1898895480, 2708184544, -2790489420, -3247213968]

def T65 : List ℤ := [
  1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738,
  401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272,
  21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840, -52843168, -196706304,
  134722224, 165742416, -80873520, 167282496, -182213314, -255874080, -145589976, 408038400,
  308120442, 101267712, -17125708, -786948864, -548895690, -447438528, 2687348496, 248758272,
  -1696965207, 611981400, -1740295368, 850430336, -1596055698, 1758697920, 2582175960,
  -1414533120, 2686677840, -3081759120, -5189203740, -1791659520, 6956478662, 1268236032,
  1902838392, 2699296768, -2790474540, -3233333376]

/-- Exact values of `|tau k|` for `k = 1, ..., 66`. -/
def tauAbs : List ℕ := [
  1, 24, 252, 1472, 4830, 6048, 16744, 84480, 113643, 115920, 534612, 370944, 577738, 401856,
  1217160, 987136, 6905934, 2727432, 10661420, 7109760, 4219488, 12830688, 18643272, 21288960,
  25499225, 13865712, 73279080, 24647168, 128406630, 29211840, 52843168, 196706304, 134722224,
  165742416, 80873520, 167282496, 182213314, 255874080, 145589976, 408038400, 308120442,
  101267712, 17125708, 786948864, 548895690, 447438528, 2687348496, 248758272, 1696965207,
  611981400, 1740295368, 850430336, 1596055698, 1758697920, 2582175960, 1414533120, 2686677840,
  3081759120, 5189203740, 1791659520, 6956478662, 1268236032, 1902838392, 2699296768, 2790474540,
  3233333376]

lemma hT13 : tauPoly 13 = T13 := by
  rw [show 13 = 0 + 13 by rfl, ← tauSteps_eq]; decide +kernel

lemma hT26 : tauPoly 26 = T26 := by
  rw [show 26 = 13 + 13 by rfl, ← tauSteps_eq, hT13]; decide +kernel

lemma hT39 : tauPoly 39 = T39 := by
  rw [show 39 = 26 + 13 by rfl, ← tauSteps_eq, hT26]; decide +kernel

lemma hT52 : tauPoly 52 = T52 := by
  rw [show 52 = 39 + 13 by rfl, ← tauSteps_eq, hT39]; decide +kernel

lemma hT65 : tauPoly 65 = T65 := by
  rw [show 65 = 52 + 13 by rfl, ← tauSteps_eq, hT52]; decide +kernel

theorem tauAbs_eq : (tauPoly 65).map Int.natAbs = tauAbs := by
  rw [hT65]; decide +kernel

noncomputable def P (r : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range r, (1 - (Polynomial.X : Polynomial ℤ) ^ (k + 1)) ^ 24

def Represents (cs : List ℤ) (Q : Polynomial ℤ) : Prop :=
  cs.length = 66 ∧ ∀ i < 66, cs.getD i 0 = Q.coeff i

lemma coeff_mul_one_sub_X_pow (Q : Polynomial ℤ) (m i : ℕ) :
    (Q * (1 - (Polynomial.X : Polynomial ℤ) ^ m)).coeff i =
      Q.coeff i - if m ≤ i then Q.coeff (i - m) else 0 := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']

lemma polyStep_rep (m : ℕ) (cs : List ℤ) (Q : Polynomial ℤ) (h : Represents cs Q) :
    Represents (polyStep m cs) (Q * (1 - (Polynomial.X : Polynomial ℤ) ^ m)) := by
  rcases h with ⟨hlen, hcoeff⟩
  have htake : (cs.take m).length = min m 66 := by rw [List.length_take, hlen]
  have hzip : (List.zipWith (· - ·) (cs.drop m) cs).length = 66 - m := by
    rw [List.length_zipWith, List.length_drop, hlen]
    omega
  have hlen' : (polyStep m cs).length = 66 := by
    rw [polyStep, List.length_append, htake, hzip]
    omega
  refine ⟨hlen', fun i hi => ?_⟩
  rw [coeff_mul_one_sub_X_pow]
  rw [List.getD_eq_getElem _ _ (by omega : i < (polyStep m cs).length)]
  simp only [polyStep]
  by_cases hlt : i < m
  · have hi_take : i < (cs.take m).length := by omega
    rw [List.getElem_append_left hi_take, List.getElem_take]
    have hc := hcoeff i hi
    rw [List.getD_eq_getElem _ _ (by omega)] at hc
    rw [hc, if_neg (by omega), sub_zero]
  · have hi_ge : (cs.take m).length ≤ i := by omega
    rw [List.getElem_append_right hi_ge]
    have hidx : i - (cs.take m).length = i - m := by omega
    have h1 : i - (cs.take m).length < (cs.drop m).length := by
      rw [List.length_drop, hlen]; omega
    have h2 : i - (cs.take m).length < cs.length := by omega
    rw [List.getElem_zipWith, List.getElem_drop]
    have hc1 := hcoeff i hi
    have hc2 := hcoeff (i - m) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)] at hc1
    rw [List.getD_eq_getElem _ _ (by omega)] at hc2
    have hadd : m + (i - m) = i := by omega
    simp only [hidx, hadd, hc1, hc2, if_pos (by omega : m ≤ i)]

lemma rep_polyStep_rep (m : ℕ) :
    ∀ (t : ℕ) (cs : List ℤ) (Q : Polynomial ℤ), Represents cs Q →
      Represents (rep (polyStep m) t cs) (Q * (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ t)
  | 0, cs, Q, h => by simpa [rep] using h
  | t + 1, cs, Q, h => by
    simp only [rep]
    have h1 := polyStep_rep m cs Q h
    have h2 := rep_polyStep_rep m t (polyStep m cs) (Q * (1 - Polynomial.X ^ m)) h1
    rwa [mul_assoc, ← pow_succ'] at h2

lemma tauPoly_rep : ∀ r : ℕ, Represents (tauPoly r) (P r)
  | 0 => by
    refine ⟨by simp [tauPoly], fun i hi => ?_⟩
    cases i with
    | zero => simp [tauPoly, P]
    | succ j =>
      simp only [tauPoly, P, Finset.prod_range_zero, Polynomial.coeff_one,
        Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  | r + 1 => by
    rw [tauPoly, tauStep, P, Finset.prod_range_succ]
    exact rep_polyStep_rep (r + 1) 24 (tauPoly r) (P r) (tauPoly_rep r)

lemma coeff_mul_one_sub_X_pow_pow_of_lt (Q : Polynomial ℤ) (m i : ℕ) (hmi : i < m) :
    ∀ t : ℕ, (Q * (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ t).coeff i = Q.coeff i
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ, ← mul_assoc, coeff_mul_one_sub_X_pow, if_neg (by omega), sub_zero]
    exact coeff_mul_one_sub_X_pow_pow_of_lt Q m i hmi t

lemma P_coeff_eq (i : ℕ) : ∀ r, i ≤ r → (P r).coeff i = (P i).coeff i
  | r, hr => by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rfl
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [P, Finset.prod_range_succ]
      change (P s * (1 - (Polynomial.X : Polynomial ℤ) ^ (s + 1)) ^ 24).coeff i = (P i).coeff i
      rw [coeff_mul_one_sub_X_pow_pow_of_lt (P s) (s + 1) i (by omega) 24]
      exact P_coeff_eq i s (by omega)

lemma getD_map_natAbs (L : List ℤ) (i : ℕ) (hi : i < L.length) :
    (L.getD i 0).natAbs = (L.map Int.natAbs).getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi),
      List.getElem_map]

lemma T65_map_natAbs : T65.map Int.natAbs = tauAbs := by decide +kernel

lemma T65_length : T65.length = 66 := by decide +kernel

theorem tau_natAbs_eq (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 66) :
    (tau k).natAbs = tauAbs.getD (k - 1) 0 := by
  have htau : tau k = (tauPoly 65).getD (k - 1) 0 := by
    unfold tau
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [mul_comm, Polynomial.coeff_mul_X]
    change (P (m + 1)).coeff m = (tauPoly 65).getD m 0
    rw [P_coeff_eq m (m + 1) (by omega), ← P_coeff_eq m 65 (by omega)]
    exact ((tauPoly_rep 65).2 m (by omega)).symm
  rw [htau, hT65, getD_map_natAbs T65 (k - 1) (by rw [T65_length]; omega), T65_map_natAbs]

/-! ### Part 2: Sieve bitmask below NN = 240100 (adapted from @mkahugu's earlier proofs) -/

/-- The primes below 491 (491^2 = 241081 > 240100). -/
def PL : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487]

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_complete {n : ℕ} (hp : n.Prime) : isPr n = true := by
  simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]

theorem PL_complete : ∀ m < 491, isPr m = true → m ∈ PL := by decide +kernel

theorem PL_two_le : ∀ d ∈ PL, 2 ≤ d := by decide +kernel

def g (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => g d c + 2 ^ (d * c)

theorem g_lt (d : ℕ) (hd : 1 ≤ d) : ∀ c, g d c < 2 ^ (d * c)
  | 0 => by simp [g]
  | c + 1 => by
    have := g_lt d hd c
    have h2 : 2 ^ (d * (c + 1)) = 2 ^ (d * c) * 2 ^ d := by rw [Nat.mul_succ, pow_add]
    have h3 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    rw [g, h2]; nlinarith

theorem g_bit (d : ℕ) (hd : 1 ≤ d) : ∀ c k, (g d c).testBit k = true ↔ ∃ t < c, k = d * t
  | 0, k => by simp [g]
  | c + 1, k => by
    have hl := g_lt d hd c
    rw [g, Nat.add_comm]
    rcases lt_trichotomy k (d * c) with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h, g_bit d hd c k]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, ?_, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | h'
        · exact h'
        · subst h'; omega
    · subst h
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hl]
      simp only [Bool.not_false, true_iff]
      exact ⟨c, by omega, rfl⟩
    · have hb : 2 ^ (d * c) + g d c < 2 ^ k := by
        calc 2 ^ (d * c) + g d c < 2 ^ (d * c) * 2 := by omega
          _ = 2 ^ (d * c + 1) := by rw [pow_succ]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.testBit_eq_false_of_lt hb]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro t ht hk
      have : d * t ≤ d * c := Nat.mul_le_mul_left d (by omega)
      omega

theorem g_mul (d : ℕ) (hd : 1 ≤ d) : ∀ c, g d c * (2 ^ d - 1) + 1 = 2 ^ (d * c)
  | 0 => by simp [g]
  | c + 1 => by
    have ih := g_mul d hd c
    have h2 : 2 ^ (d * (c + 1)) = 2 ^ (d * c) * 2 ^ d := by rw [Nat.mul_succ, pow_add]
    obtain ⟨e, he1, he2⟩ : ∃ e, 2 ^ d - 1 = e ∧ 2 ^ d = e + 1 :=
      ⟨2 ^ d - 1, rfl, by have := Nat.one_le_two_pow (n := d); omega⟩
    rw [g, h2]
    rw [he1] at ih ⊢
    rw [he2, ← ih]; ring

theorem g_eq (d : ℕ) (hd : 1 ≤ d) (c : ℕ) : (2 ^ (d * c) - 1) / (2 ^ d - 1) = g d c := by
  have h := g_mul d hd c
  have hp : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  apply Nat.div_eq_of_eq_mul_left hp; omega

def NN : ℕ := 240100

def cnt (d : ℕ) : ℕ := (NN - d * d) / d + 1

def mk (d : ℕ) : ℕ := ((2 ^ (d * cnt d) - 1) / (2 ^ d - 1)) <<< (d * d)

theorem mk_bit (d k : ℕ) (hd : 1 ≤ d) :
    (mk d).testBit k = true ↔ d * d ≤ k ∧ ∃ t < cnt d, k - d * d = d * t := by
  rw [mk, g_eq d hd, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, g_bit d hd]

def CC : ℕ := PL.foldr (fun d acc => acc ||| mk d) 3

theorem CC_bit_aux (k : ℕ) :
    ∀ L : List ℕ, (L.foldr (fun d acc => acc ||| mk d) 3).testBit k = true ↔
      k < 2 ∨ ∃ d ∈ L, (mk d).testBit k = true
  | [] => by
    simp only [List.foldr_nil, List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · intro h; by_contra h'
      rw [Nat.testBit_eq_false_of_lt (show 3 < 2 ^ k from by
        calc 3 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))] at h
      exact absurd h (by simp)
    · intro h; interval_cases k <;> decide
  | a :: L => by
    rw [List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true, CC_bit_aux k L]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

theorem CC_prime (k : ℕ) (hk : k < NN) : CC.testBit k = false ↔ k.Prime := by
  rw [← Bool.not_eq_true, CC, CC_bit_aux]
  constructor
  · intro h
    have h2 : 2 ≤ k := by by_contra h2; exact h (Or.inl (by omega))
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hm := Nat.minFac_prime (show k ≠ 1 by omega)
    have hm2 := hm.two_le
    have hkk : k.minFac * k.minFac ≤ k := by nlinarith [hsq]
    have h491 : k.minFac < 491 := by
      by_contra h'
      have : 491 * 491 ≤ k.minFac * k.minFac := Nat.mul_le_mul (by omega) (by omega)
      simp only [NN] at hk; omega
    apply h; right
    refine ⟨k.minFac, PL_complete _ h491 (isPr_complete hm), (mk_bit _ _ (by omega)).2 ⟨hkk, ?_⟩⟩
    obtain ⟨q, hq⟩ := Nat.minFac_dvd k
    refine ⟨q - k.minFac, ?_, ?_⟩
    · simp only [cnt, NN] at hk ⊢
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
      have : k.minFac * (q - k.minFac) = k - k.minFac * k.minFac := by rw [Nat.mul_sub]; omega
      rw [Nat.mul_comm] at this; omega
    · rw [Nat.mul_sub]; omega
  · intro hp h
    rcases h with h | ⟨d, hd, hb⟩
    · have := hp.two_le; omega
    · have h2 := PL_two_le d hd
      obtain ⟨hdd, t, _, ht⟩ := (mk_bit d k (by omega)).1 hb
      have hdk : d ∣ k := ⟨d + t, by rw [Nat.mul_add]; omega⟩
      rcases hp.eq_one_or_self_of_dvd d hdk with h' | h'
      · omega
      · subst h'; nlinarith

def isSievePrime (p : ℕ) : Bool := decide (p < NN) && !CC.testBit p

lemma isSievePrime_sound (p : ℕ) (h : isSievePrime p = true) : p.Prime := by
  simp only [isSievePrime, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact (CC_prime p h.1).1 h.2

/-! ### Part 3: Fast modular exponentiation and shared-exponent Pocklington primality -/

def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, a, e, m, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * a) % m else acc
      modPowAux f ((a * a) % m) (e / 2) m acc'

lemma modPowAux_eq :
    ∀ (f a e m acc : ℕ), 0 < m → acc < m → e < 2 ^ f →
      modPowAux f a e m acc = (acc * a ^ e) % m
  | 0, a, e, m, acc, _, hacc, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPowAux, Nat.mod_eq_of_lt hacc]
  | f + 1, a, e, m, acc, hm, hacc, he => by
    unfold modPowAux
    by_cases he0 : e = 0
    · subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · have he0b : (e == 0) = false := beq_false_of_ne he0
      rw [he0b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ f := by
        rw [pow_succ'] at he
        omega
      by_cases hodd : e % 2 = 1
      · have hoddb : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hoddb, ↓reduceIte]
        rw [modPowAux_eq f ((a * a) % m) (e / 2) m ((acc * a) % m) hm (Nat.mod_lt _ hm) hhalf]
        have hpow : a ^ e = a * (a * a) ^ (e / 2) := by
          conv_lhs => rw [show e = 2 * (e / 2) + 1 by omega]
          rw [pow_add, pow_one, mul_comm, pow_mul, pow_two]
        rw [hpow, ← mul_assoc, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      · have hoddb : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hoddb, Bool.false_eq_true, ↓reduceIte]
        rw [modPowAux_eq f ((a * a) % m) (e / 2) m acc hm hacc hhalf]
        have hpow : a ^ e = (a * a) ^ (e / 2) := by
          conv_lhs => rw [show e = 2 * (e / 2) by omega]
          rw [pow_mul, pow_two]
        rw [hpow, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

def modPow (a e m : ℕ) : ℕ :=
  modPowAux 64 (a % m) e m (1 % m)

lemma modPow_eq (a e m : ℕ) (hm : 2 ≤ m) (he : e < 2 ^ 64) :
    modPow a e m = a ^ e % m := by
  unfold modPow
  rw [modPowAux_eq 64 (a % m) e m (1 % m) (by omega) (Nat.mod_lt _ (by omega)) he]
  rw [Nat.mod_eq_of_lt (by omega : 1 < m), one_mul, ← Nat.pow_mod]

theorem pocklington (p a F : ℕ) (qs : List ℕ)
    (hp : 2 ≤ p)
    (hF : F ∣ p - 1)
    (hsq : p ≤ F * F)
    (hqs_cover : ∀ q, q.Prime → q ∣ F → q ∈ qs)
    (ha1 : a ^ (p - 1) % p = 1)
    (ha2 : ∀ q ∈ qs, Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1) :
    p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have : Fact r.Prime := ⟨hr_prime⟩
  set x : ZMod r := (a : ZMod r)
  have hmod_p : a ^ (p - 1) ≡ 1 [MOD p] := by
    rw [Nat.ModEq, ha1, Nat.mod_eq_of_lt (by omega)]
  have hmod_r : a ^ (p - 1) ≡ 1 [MOD r] := hmod_p.of_dvd hr_dvd
  have hx_pow : x ^ (p - 1) = 1 := by
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff (a ^ (p - 1)) 1 r).mpr hmod_r
    simpa only [Nat.cast_pow, Nat.cast_one] using hcast
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at hx_pow
    exact zero_ne_one hx_pow
  have hd_dvd_pm1 : orderOf x ∣ p - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hd_dvd_rm1 : orderOf x ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  obtain ⟨t, ht⟩ := hd_dvd_pm1
  have hcop : Nat.Coprime F t := by
    by_contra hnc
    have hF_pos : 0 < F := by nlinarith
    have hg_pos : 0 < Nat.gcd F t := Nat.gcd_pos_of_pos_left t hF_pos
    have hg_ne1 : Nat.gcd F t ≠ 1 := hnc
    set q := (Nat.gcd F t).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_g : q ∣ Nat.gcd F t := Nat.minFac_dvd _
    have hq_dvd_F : q ∣ F := dvd_trans hq_dvd_g (Nat.gcd_dvd_left F t)
    have hq_dvd_t : q ∣ t := dvd_trans hq_dvd_g (Nat.gcd_dvd_right F t)
    have hgcd1 : Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1 :=
      ha2 q (hqs_cover q hq_prime hq_dvd_F)
    obtain ⟨t', ht'⟩ := hq_dvd_t
    have hdiv : (p - 1) / q = orderOf x * t' := by
      have : p - 1 = q * (orderOf x * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hq_prime.pos]
    have hx_div : x ^ ((p - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have hmod_q : a ^ ((p - 1) / q) ≡ 1 [MOD r] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa only [Nat.cast_pow, Nat.cast_one] using hx_div
    set m := a ^ ((p - 1) / q) % p
    have hm_mod : m ≡ 1 [MOD r] :=
      ((Nat.mod_modEq (a ^ ((p - 1) / q)) p).of_dvd hr_dvd).trans hmod_q
    have hm_ge1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hgcd1
      simp only [Nat.zero_sub, Nat.gcd_zero_left] at hgcd1
      omega
    have hr_dvd_m1 : r ∣ m - 1 := by
      rw [Nat.ModEq] at hm_mod
      have h1r : 1 % r = 1 := Nat.mod_eq_of_lt hr_prime.one_lt
      rw [h1r] at hm_mod
      have : (m - 1) % r = 0 := by
        have hdiv_mod := Nat.div_add_mod m r
        have : m - 1 = r * (m / r) := by omega
        rw [this, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hr_dvd_1 : r ∣ 1 := by
      rw [← hgcd1]
      exact Nat.dvd_gcd hr_dvd_m1 hr_dvd
    have := hr_prime.two_le
    have := Nat.le_of_dvd (by omega) hr_dvd_1
    omega
  have hF_dvd_ord : F ∣ orderOf x := hcop.dvd_of_dvd_mul_right (ht ▸ hF)
  have hF_dvd_rm1 : F ∣ r - 1 := dvd_trans hF_dvd_ord hd_dvd_rm1
  have hr2 : 2 ≤ r := hr_prime.two_le
  have hF_le : F ≤ r - 1 := Nat.le_of_dvd (by omega) hF_dvd_rm1
  have hF_lt : F < r := by omega
  have : F * F < r * r := Nat.mul_lt_mul'' hF_lt hF_lt
  omega

def stripPow (q : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, m, acc => (m, acc)
  | fuel + 1, m, acc =>
    if m % q == 0 then stripPow q fuel (m / q) (acc * q) else (m, acc)

lemma stripPow_spec (q : ℕ) (hq : q.Prime) :
    ∀ (fuel m acc N : ℕ), acc * m = N →
      (∀ r, r.Prime → r ∣ acc → r = q) →
      (stripPow q fuel m acc).2 * (stripPow q fuel m acc).1 = N ∧
      (∀ r, r.Prime → r ∣ (stripPow q fuel m acc).2 → r = q)
  | 0, m, acc, N, hmul, hacc => ⟨hmul, hacc⟩
  | fuel + 1, m, acc, N, hmul, hacc => by
    unfold stripPow
    by_cases hdvd : m % q = 0
    · have hb : (m % q == 0) = true := beq_iff_eq.mpr hdvd
      simp only [hb, ↓reduceIte]
      have hqm : q * (m / q) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
      apply stripPow_spec q hq fuel (m / q) (acc * q) N
      · rw [mul_assoc, hqm, hmul]
      · intro r hr hrd
        rcases hr.dvd_mul.mp hrd with h1 | h2
        · exact hacc r hr h1
        · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h2
    · have hb : (m % q == 0) = false := beq_false_of_ne hdvd
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hmul, hacc⟩

def stripList : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], m, acc => (m, acc)
  | q :: rest, m, acc =>
    let p := stripPow q 48 m 1
    stripList rest p.1 (acc * p.2)

lemma stripList_spec :
    ∀ (qs : List ℕ) (m acc : ℕ),
      (∀ q ∈ qs, q.Prime) →
      (stripList qs m acc).2 * (stripList qs m acc).1 = acc * m ∧
      (∀ r, r.Prime → r ∣ (stripList qs m acc).2 → r ∣ acc ∨ r ∈ qs)
  | [], m, acc, _ => ⟨rfl, fun _ _ h => Or.inl h⟩
  | q :: rest, m, acc, hqs => by
    have hq : q.Prime := hqs q (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.Prime := fun x hx => hqs x (List.mem_cons_of_mem _ hx)
    have hsp := stripPow_spec q hq 48 m 1 m (one_mul m) (fun r hr hr1 => absurd hr1 hr.not_dvd_one)
    simp only [stripList]
    have hih := stripList_spec rest (stripPow q 48 m 1).1 (acc * (stripPow q 48 m 1).2) hrest
    refine ⟨?_, ?_⟩
    · rw [hih.1, mul_assoc, hsp.1]
    · intro r hr hrd
      rcases hih.2 r hr hrd with h1 | h2
      · rcases hr.dvd_mul.mp h1 with h1a | h1b
        · exact Or.inl h1a
        · exact Or.inr (List.mem_cons.mpr (Or.inl (hsp.2 r hr h1b)))
      · exact Or.inr (List.mem_cons.mpr (Or.inr h2))

def listProd : List ℕ → ℕ
  | [] => 1
  | q :: rest => q * listProd rest

lemma listProd_pos : ∀ qs : List ℕ, (∀ q ∈ qs, q.Prime) → 0 < listProd qs
  | [], _ => by simp [listProd]
  | q :: rest, h => by
    simp only [listProd]
    exact Nat.mul_pos (h q (List.mem_cons_self ..)).pos
      (listProd_pos rest (fun x hx => h x (List.mem_cons_of_mem _ hx)))

def checkExpStep (p cur : ℕ) : List ℕ → ℕ
  | [] => cur
  | r :: rs => modPow cur (listProd (r :: rs)) p

def checkExp (p : ℕ) : ℕ → List ℕ → Bool
  | cur, [] => cur == 1
  | cur, q :: rest =>
    (Nat.gcd (checkExpStep p cur rest - 1) p == 1) && checkExp p (modPow cur q p) rest

lemma checkExp_sound (p a : ℕ) (hp : 2 ≤ p) (hlt : p - 1 < 2 ^ 64) :
    ∀ (rest : List ℕ) (e cur : ℕ),
      (∀ q ∈ rest, q.Prime) →
      e * listProd rest = p - 1 →
      cur = a ^ e % p →
      checkExp p cur rest = true →
      a ^ (p - 1) % p = 1 ∧ ∀ q ∈ rest, Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1
  | [], e, cur, _, he, hcur, hchk => by
    simp only [listProd, mul_one] at he
    simp only [checkExp, beq_iff_eq] at hchk
    refine ⟨?_, fun _ h => nomatch h⟩
    rw [← he, ← hcur, hchk]
  | q :: tl, e, cur, hpr, he, hcur, hchk => by
    have hq : q.Prime := hpr q (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    have hQpos : 0 < listProd tl := listProd_pos tl htl
    have hqpos : 0 < q := hq.pos
    simp only [listProd] at he
    have hepos : 0 < e := by
      by_contra h0
      have : e = 0 := by omega
      rw [this, zero_mul] at he; omega
    have h1 : 1 ≤ e * listProd tl := Nat.mul_pos hepos hQpos
    have hq_lt : q < 2 ^ 64 := by
      have hle : q ≤ q * (e * listProd tl) := Nat.le_mul_of_pos_right q h1
      have heq : q * (e * listProd tl) = e * (q * listProd tl) := by ring
      omega
    have h2 : 1 ≤ e * q := Nat.mul_pos hepos hqpos
    have htl_lt : listProd tl < 2 ^ 64 := by
      have hle : listProd tl ≤ listProd tl * (e * q) := Nat.le_mul_of_pos_right _ h2
      have heq : listProd tl * (e * q) = e * (q * listProd tl) := by ring
      omega
    have hdiv_q : (p - 1) / q = e * listProd tl := by
      have : p - 1 = q * (e * listProd tl) := by rw [← he]; ring
      rw [this, Nat.mul_div_cancel_left _ hqpos]
    simp only [checkExp, Bool.and_eq_true, beq_iff_eq] at hchk
    have hy_eq : checkExpStep p cur tl = a ^ ((p - 1) / q) % p := by
      cases tl with
      | nil =>
        simp only [checkExpStep, listProd, mul_one] at hdiv_q ⊢
        rw [hdiv_q, hcur]
      | cons r rs =>
        simp only [checkExpStep]
        rw [modPow_eq cur (listProd (r :: rs)) p hp htl_lt, hcur, ← Nat.pow_mod, ← pow_mul, hdiv_q]
    have hgcd_q : Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1 := by
      rw [← hy_eq]; exact hchk.1
    have hnext_cur : modPow cur q p = a ^ (e * q) % p := by
      rw [modPow_eq cur q p hp hq_lt, hcur, ← Nat.pow_mod, ← pow_mul]
    have hnext_e : (e * q) * listProd tl = p - 1 := by rw [mul_assoc, he]
    have hih := checkExp_sound p a hp hlt tl (e * q) (modPow cur q p) htl hnext_e hnext_cur hchk.2
    refine ⟨hih.1, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hgcd_q
    · exact hih.2 r hmem

def checkPockWith (isPrFn : ℕ → Bool) (p a : ℕ) (qs : List ℕ) : Bool :=
  decide (2 ≤ p) &&
  decide (p - 1 < 2 ^ 64) &&
  qs.all isPrFn &&
  ((p - 1) % listProd qs == 0) &&
  decide (p ≤ (stripList qs (p - 1) 1).2 * (stripList qs (p - 1) 1).2) &&
  checkExp p (modPow a ((p - 1) / listProd qs) p) qs

theorem checkPockWith_sound (isPrFn : ℕ → Bool) (hpr : ∀ q, isPrFn q = true → q.Prime)
    (p a : ℕ) (qs : List ℕ) (h : checkPockWith isPrFn p a qs = true) : p.Prime := by
  simp only [checkPockWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hp2, hlt⟩, hall⟩, hmod⟩, hsq⟩, hexp⟩
  have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => hpr q (hall q hq)
  have hQ_dvd : listProd qs ∣ p - 1 := Nat.dvd_of_mod_eq_zero hmod
  have he_mul : (p - 1) / listProd qs * listProd qs = p - 1 := Nat.div_mul_cancel hQ_dvd
  have he_lt : (p - 1) / listProd qs < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
  have hcur : modPow a ((p - 1) / listProd qs) p = a ^ ((p - 1) / listProd qs) % p :=
    modPow_eq a ((p - 1) / listProd qs) p hp2 he_lt
  have hce := checkExp_sound p a hp2 hlt qs ((p - 1) / listProd qs)
    (modPow a ((p - 1) / listProd qs) p) hqs_pr he_mul hcur hexp
  have hst := stripList_spec qs (p - 1) 1 hqs_pr
  rw [one_mul] at hst
  refine pocklington p a (stripList qs (p - 1) 1).2 qs hp2 ⟨_, hst.1.symm⟩ hsq ?_ hce.1 hce.2
  intro q hq hqdvd
  rcases hst.2 q hq hqdvd with h1 | hmem
  · exact absurd h1 hq.not_dvd_one
  · exact hmem

/-! ### Part 4: The 5 larger prime factors of `|tau k|` (`≥ NN`) -/

def bigPrimeCerts : List (ℕ × ℕ × List ℕ) := [
  (389111, 2, [233, 167]),
  (1285069, 2, [107089]),
  (3961159, 2, [34747]),
  (7998061, 2, [139, 137]),
  (11543981, 2, [82457])]

theorem bigPrimeCerts_ok :
    bigPrimeCerts.all (fun x => checkPockWith isSievePrime x.1 x.2.1 x.2.2) = true := by
  decide +kernel

def bigPrimes : List ℕ := [389111, 1285069, 3961159, 7998061, 11543981]

theorem bigPrimes_prime : ∀ q ∈ bigPrimes, q.Prime := by
  intro q hq
  have hall := List.all_eq_true.mp bigPrimeCerts_ok
  have hmem : ∃ x ∈ bigPrimeCerts, x.1 = q := by
    revert q hq
    decide +kernel
  rcases hmem with ⟨x, hx, rfl⟩
  exact checkPockWith_sound isSievePrime isSievePrime_sound x.1 x.2.1 x.2.2 (hall x hx)

def isKnownPrime (q : ℕ) : Bool :=
  isSievePrime q || bigPrimes.contains q

lemma isKnownPrime_sound (q : ℕ) (h : isKnownPrime q = true) : q.Prime := by
  simp only [isKnownPrime, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with h1 | h2
  · exact isSievePrime_sound q h1
  · exact bigPrimes_prime q h2

/-! ### Part 5: Entry checker and chunk verification -/

inductive Entry : Type
  | s (k : ℕ)
  | p1 (k a q1 : ℕ)
  | p2 (k a q1 q2 : ℕ)
  | p3 (k a q1 q2 q3 : ℕ)
  | pm (k a : ℕ) (qs : List ℕ)

def Entry.k : Entry → ℕ
  | .s k => k
  | .p1 k _ _ => k
  | .p2 k _ _ _ => k
  | .p3 k _ _ _ _ => k
  | .pm k _ _ => k

def checkEntry (n : ℕ) (e : Entry) : Bool :=
  let k := e.k
  decide (1 ≤ k) && decide (k ≤ n) && decide (k ≤ 66) &&
  let p := tauAbs.getD (k - 1) 0 * n + 1
  match e with
  | .s _ => isSievePrime p
  | .p1 _ a q1 => checkPockWith isKnownPrime p a [q1]
  | .p2 _ a q1 q2 => checkPockWith isKnownPrime p a [q1, q2]
  | .p3 _ a q1 q2 q3 => checkPockWith isKnownPrime p a [q1, q2, q3]
  | .pm _ a qs => checkPockWith isKnownPrime p a qs

theorem checkEntry_sound (n : ℕ) (e : Entry) (h : checkEntry n e = true) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hk1, hkn⟩, hk66⟩, hp⟩
  refine ⟨e.k, hk1, hkn, ?_⟩
  rw [tau_natAbs_eq e.k hk1 hk66]
  cases e with
  | s k => exact isSievePrime_sound _ hp
  | p1 k a q1 => exact checkPockWith_sound isKnownPrime isKnownPrime_sound _ a [q1] hp
  | p2 k a q1 q2 => exact checkPockWith_sound isKnownPrime isKnownPrime_sound _ a [q1, q2] hp
  | p3 k a q1 q2 q3 => exact checkPockWith_sound isKnownPrime isKnownPrime_sound _ a [q1, q2, q3] hp
  | pm k a qs => exact checkPockWith_sound isKnownPrime isKnownPrime_sound _ a qs hp

def checkChunk (start : ℕ) : List Entry → Bool
  | [] => true
  | e :: rest => if checkEntry start e then checkChunk (start + 1) rest else false

theorem checkChunk_sound :
    ∀ (L : List Entry) (start : ℕ),
      checkChunk start L = true →
      ∀ n, start ≤ n → n < start + L.length →
        ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | e :: rest, start, h, n, h1, h2 => by
    simp only [checkChunk] at h
    split at h
    · rename_i he
      by_cases hn : n = start
      · rw [hn]; exact checkEntry_sound start e he
      · exact checkChunk_sound rest (start + 1) h n (by omega) (by simp at h2; omega)
    · cases h

theorem checkChunkLen_sound (start len : ℕ) (L : List Entry)
    (h : ((L.length == len) && checkChunk start L) = true) :
    ∀ n, start ≤ n → n < start + len →
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  intro n h1 h2
  exact checkChunk_sound L start h.2 n h1 (h.1 ▸ h2)
def C0 : List Entry := [
  .s 1, .s 1, .s 2, .s 1, .s 5, .s 1, .s 5, .s 2, .s 3, .s 1, .s 4, .s 1, .s 2, .s 2, .p2 12 13 3 2, .s 1, .s 2, .s 1, .s 2, .s 5, .p2 14 5 7 2, .s 1, .s 4, .s 2, .s 2, .s 3, .s 5, .s 1, .s 3, .s 1, .s 5, .s 2, .s 3, .s 6, .s 3, .s 1,
  .p3 21 5 37 7 2, .p3 15 2 23 7 3, .s 2, .s 1, .s 3, .s 1, .s 2, .p2 12 5 23 2, .s 5, .s 1, .s 2, .s 2, .p2 6 5 7 2, .s 2, .s 3, .s 1, .s 4, .s 2, .s 2, .p2 21 11 7 2, .p1 43 2 186149, .s 1, .s 3, .s 1, .s 3, .s 2, .s 3, .p2 5 11 23 2, .s 3, .s 1,
  .s 2, .s 3, .s 2, .s 1, .s 4, .s 1, .s 2, .s 2, .s 2, .p2 6 13 3 2, .p3 10 13 23 7 2, .s 1, .p3 15 2 79 7 3, .s 3, .s 4, .s 1, .s 2, .s 2, .p2 6 11 3 2, .s 3, .s 2, .s 1, .s 2, .s 2, .p2 6 11 7 2, .p2 12 17 23 2, .s 4, .s 3, .s 2, .s 1,
  .p2 7 2 97 23, .s 3, .s 2, .s 1, .s 3, .s 1, .s 2, .s 3, .s 2, .s 1, .p2 5 2 107 23, .s 1, .s 2, .s 4, .s 4, .s 1, .s 2, .s 3, .p2 13 2 1423 29, .p2 8 7 29 2, .p3 5 5 23 13 3, .s 2, .s 2, .s 3, .s 3, .p2 6 5 61 2, .s 2, .s 3, .s 2, .s 1, .s 2,
  .s 3, .p2 6 2 43 3, .s 1, .s 3, .s 2, .p2 16 3 241 2, .s 2, .p2 10 2 5 3, .s 1, .p2 6 5 137 2, .s 1, .p2 7 2 139 23, .s 2, .s 3, .p2 6 5 71 2, .s 2, .s 2, .s 3, .s 3, .s 2, .s 1, .s 3, .s 1, .s 3, .p2 12 13 23 2, .s 2, .s 2, .p2 24 19 31 2, .s 1,
  .s 2, .s 2, .p2 6 2 53 3, .p2 7 3 23 2, .s 4, .s 1, .s 3, .p2 6 5 41 2, .p3 5 3 23 11 5, .s 1, .p2 8 13 167 2, .s 3, .s 2, .s 3, .s 3, .s 1, .s 2, .s 2, .s 2, .p3 5 13 23 11 2, .p2 6 2 59 3, .s 1, .s 2, .s 1, .s 3, .p2 5 2 23 7, .p2 4 5 61 2,
  .p2 5 13 23 2, .s 2, .p2 20 13 23 2, .p3 5 2 23 17 11, .s 2, .s 3, .s 1, .p2 4 3 191 2, .s 1, .p2 7 2 193 23, .s 2, .p2 13 2 1423 29, .s 1, .s 2, .s 1, .p2 11 2 199 149, .s 2, .p2 4 5 67 2, .p2 5 2 101 23, .s 3, .p2 8 7 17 2, .p2 5 2 41 5, .s 3,
  .s 2, .s 2, .p3 6 10 19 3 2, .s 1, .s 3, .p2 20 11 23 2, .s 2, .p2 6 5 107 2, .s 3, .p2 9 2 61 3, .s 2, .s 2, .p2 6 3 73 3, .s 2, .p2 8 7 17 2, .s 1, .s 3, .p1 4 3 2, .s 3, .s 1, .s 2, .s 1, .s 3, .s 2, .p2 5 2 23 7, .s 1, .p2 5 2 233 23,
  .p2 8 7 3 2, .s 2, .s 3, .s 2, .s 1, .s 2, .s 1, .s 3, .p2 6 10 11 2, .p2 10 3 23 3, .s 2, .s 2, .p2 6 13 3 2, .p2 8 29 19 2, .s 2, .p2 6 2 83 3, .s 1]

def C1 : List Entry := [
  .p2 5 2 251 23, .p2 6 5 3 2, .s 2, .p2 5 2 127 23, .s 2, .s 1, .p2 14 5 257 2, .p2 4 5 43 2, .s 2, .s 3, .p2 4 5 29 2, .s 1, .p2 4 3 263 2, .s 2, .s 2, .s 3, .p2 6 2 89 3, .s 1, .s 3, .s 1, .p1 29 2 389111, .s 2, .s 2, .s 2, .p3 12 13 23 5 2, .s 1,
  .p2 5 2 277 23, .s 2, .s 3, .s 1, .p3 42 5 281 7 2, .s 1, .s 2, .s 3, .s 2, .s 3, .p2 5 3 41 7, .s 3, .p2 5 2 23 17, .s 2, .p2 4 5 97 2, .s 1, .p2 4 3 293 2, .s 2, .p2 5 3 59 5, .p2 6 13 37 2, .s 2, .p2 7 2 149 23, .s 2, .p2 5 3 23 5, .s 3,
  .p2 8 7 151 2, .p2 5 5 101 23, .s 2, .s 2, .s 1, .s 2, .s 2, .s 2, .s 1, .p2 6 11 311 2, .s 1, .s 3, .s 2, .s 2, .s 1, .p2 5 2 317 23, .p3 7 5 53 23 2, .p1 29 2 389111, .s 2, .p2 6 2 107 3, .p2 5 3 23 7, .s 2, .s 3, .s 3, .s 3, .p2 6 2 109 3, .s 2,
  .p2 8 19 47 2, .s 1, .p2 8 13 331 2, .p2 27 2 359 3, .s 2, .s 2, .s 3, .s 1, .s 2, .p2 4 3 13 2, .s 3, .s 2, .s 3, .s 2, .s 2, .s 3, .p2 5 2 23 5, .s 1, .s 2, .s 1, .s 2, .p2 6 13 7 2, .p2 4 7 3 2, .s 1, .p2 5 2 353 23, .s 3, .s 2, .p2 6 17 89 2,
  .p2 15 5 7 3, .s 1, .s 3, .s 2, .p2 5 2 23 19, .s 2, .s 2, .s 2, .s 2, .s 1, .p2 12 13 367 2, .s 3, .p3 5 2 41 23 3, .s 3, .s 3, .s 1, .s 3, .p3 5 2 23 17 11, .s 2, .p2 6 11 47 2, .s 2, .s 1, .p2 6 5 379 2, .p2 8 13 5 2, .s 3, .s 1, .s 3, .s 3,
  .s 2, .p2 4 3 193 2, .p1 43 2 186149, .s 1, .s 2, .p2 4 19 23 2, .s 3, .p2 5 2 23 7, .s 2, .s 3, .p2 6 19 79 2, .s 1, .p2 5 2 397 23, .s 3, .s 3, .s 1, .p2 6 11 401 2, .s 2, .p2 7 6 31 13, .s 2, .s 2, .p2 8 13 29 2, .s 2, .s 1, .s 2, .p2 4 3 41 2,
  .s 3, .p2 6 5 103 2, .p1 29 2 389111, .p2 6 15 3 2, .p2 12 11 83 2, .p2 10 11 23 2, .s 2, .s 1, .p2 4 3 419 2, .s 1, .p2 10 2 421 23, .p2 8 13 211 2, .p3 5 2 47 23 3, .s 2, .s 3, .p2 4 5 71 2, .p2 8 13 61 2, .s 2, .s 3, .s 1, .p2 24 17 431 2, .s 1,
  .p2 35 2 433 23, .p2 5 2 31 7, .s 3, .s 3, .p2 12 11 23 2, .s 1, .s 3, .s 3, .p2 5 3 7 3, .s 1, .s 3, .s 2, .p2 5 2 89 5, .p2 14 5 223 2, .s 2, .s 1, .s 3, .p2 4 7 5 2, .p1 43 2 186149, .p2 6 5 113 2, .s 3, .p2 5 2 227 23, .s 3, .s 1,
  .p2 5 2 457 23, .s 2, .p2 12 5 3 2, .s 1, .p2 4 3 461 2, .s 1, .s 2, .s 3, .s 2, .s 1, .p2 6 5 467 2, .s 3, .s 2, .p2 4 3 47 2, .p2 6 7 157 3, .s 2, .s 2, .p2 4 11 79 2, .s 3, .s 3, .p2 6 5 53 3, .s 1, .s 2, .p1 4 13 2, .p3 5 2 37 23 13,
  .p2 6 5 241 2, .s 2, .s 2, .p2 12 17 97 2, .s 1, .s 2, .p2 4 3 61 2, .s 3, .s 1, .s 3, .p2 13 2 1423 41, .s 2, .s 3, .p2 16 13 241 2, .p3 5 11 31 23 2, .p2 5 2 71 7, .s 1, .p2 12 5 499 2, .s 3]

def C2 : List Entry := [
  .p3 10 2 167 23 3, .s 1, .s 2, .s 2, .s 3, .p2 4 5 23 2, .p2 8 7 13 2, .s 1, .p2 4 3 509 2, .s 2, .p2 5 3 73 7, .s 2, .s 3, .s 3, .p2 12 11 103 2, .p2 4 5 43 2, .s 2, .s 2, .s 2, .s 1, .s 3, .s 1, .s 2, .s 2, .s 2, .p2 6 13 263 2, .p2 27 3 359 3,
  .p1 37 2 3961159, .s 2, .s 2, .s 3, .p2 6 5 7 2, .p2 4 3 41 2, .p2 5 3 89 23, .s 2, .p2 4 3 67 2, .s 2, .p2 8 13 269 2, .s 3, .s 1, .s 3, .s 2, .s 2, .s 3, .s 3, .s 1, .p2 20 2 547 23, .p2 4 3 137 2, .s 2, .p2 5 2 23 5, .p3 5 2 29 23 19, .s 2,
  .p2 7 2 79 7, .s 2, .s 3, .s 1, .p2 10 2 557 23, .s 3, .s 2, .s 2, .p3 10 5 23 17 3, .s 1, .s 2, .s 2, .s 3, .p2 5 2 283 23, .p2 7 2 7 3, .s 1, .p2 6 5 569 2, .s 1, .p2 6 13 571 2, .s 2, .p2 4 5 191 2, .p2 5 2 41 7, .p2 4 6 23 2, .s 1,
  .p2 6 5 577 2, .s 2, .p2 4 17 193 2, .s 2, .p2 5 2 83 7, .p3 7 17 97 23 2, .s 3, .p2 6 5 73 2, .p2 4 11 23 2, .s 1, .p2 6 5 587 2, .p2 4 5 7 2, .s 3, .p3 10 19 59 5 2, .s 3, .s 1, .p2 12 5 593 2, .s 3, .s 2, .s 3, .p2 6 2 199 3, .s 1,
  .p2 4 3 599 2, .s 1, .p2 5 2 601 23, .s 2, .p2 4 5 67 2, .p2 20 17 23 2, .s 3, .s 1, .p2 14 5 607 2, .s 2, .s 3, .p2 6 11 61 2, .p2 11 2 149 13, .s 1, .s 2, .s 2, .s 3, .s 1, .p1 29 2 389111, .s 1, .p2 5 2 619 23, .s 3, .s 3, .s 2, .p2 5 3 89 7,
  .p1 4 7 2, .p2 7 3 23 5, .p2 6 13 313 2, .p2 16 5 241 2, .s 2, .p2 8 13 37 2, .s 1, .s 3, .p2 5 2 79 23, .s 2, .s 2, .s 2, .p2 6 13 3 2, .s 2, .s 2, .p2 5 2 71 3, .s 1, .p2 10 2 641 23, .s 1, .p2 5 2 643 23, .s 3, .p2 4 7 43 2, .s 1,
  .p2 12 11 647 2, .p2 8 7 3 2, .p1 43 2 186149, .s 2, .p2 6 2 7 3, .s 1, .p2 12 5 653 2, .s 3, .p2 17 2 2383 131, .s 3, .p2 5 2 73 3, .s 1, .s 2, .s 1, .p2 10 2 661 23, .s 2, .s 2, .s 2, .p3 15 5 7 5 3, .p2 9 3 61 3, .p2 8 17 29 2, .s 2, .s 2,
  .p2 12 11 67 2, .s 3, .s 1, .p2 5 2 673 23, .p2 4 3 337 2, .s 3, .s 1, .s 2, .s 2, .p2 8 13 97 2, .p3 10 22 23 5 2, .p2 4 5 227 2, .s 1, .p2 5 2 683 23, .s 2, .p2 5 2 137 5, .p2 24 13 7 2, .p2 24 13 229 2, .p2 10 11 43 2, .s 3, .s 1,
  .p2 15 2 691 7, .p2 10 11 173 2, .s 2, .s 2, .s 3, .s 3, .s 2, .s 3, .p2 12 5 233 2, .s 1, .p2 6 11 701 2, .p2 5 7 23 3, .p2 27 2 359 3, .s 3, .s 2, .s 3, .p2 6 2 101 7, .s 1, .p2 18 2 709 3, .s 2, .s 3, .p2 7 3 89 2, .p2 4 3 23 2, .s 2, .s 3,
  .p2 4 3 179 2, .s 2, .s 1, .s 2, .p2 6 11 3 2, .s 3, .p2 40 17 19 2, .p2 4 5 241 2, .s 2, .s 2, .s 1, .s 2, .p3 10 31 23 7 2, .s 2, .p2 6 13 73 2, .p2 8 7 43 2, .s 1, .p2 7 2 733 23, .s 3, .s 3, .p1 8 7 2, .p3 5 2 67 23 11, .s 1, .s 2, .s 2, .s 3,
  .s 1, .s 3, .p2 4 7 31 2, .s 2, .p2 6 19 373 2, .s 2, .p2 8 29 11 2, .s 2, .s 1]

def C3 : List Entry := [
  .s 3, .s 2, .s 3, .s 2, .s 2, .s 1, .s 2, .p2 18 2 379 3, .s 2, .s 1, .s 3, .s 2, .s 2, .s 3, .s 3, .p2 5 2 383 23, .p2 8 7 59 2, .s 1, .s 2, .s 2, .p2 5 2 257 23, .s 1, .s 2, .s 3, .p2 16 3 241 2, .p2 26 5 1423 2, .p3 10 3 37 7 3, .p2 7 2 389 23,
  .p2 8 13 41 2, .s 3, .p2 24 17 11 2, .p2 28 3 23 2, .s 2, .s 3, .p2 5 2 157 5, .s 1, .p2 5 2 787 23, .s 2, .s 3, .s 3, .p2 8 13 113 2, .s 2, .p2 8 17 61 2, .p2 5 3 397 23, .s 2, .s 1, .p2 5 2 797 23, .p3 10 11 7 3 2, .p3 6 5 47 3 2, .p1 8 19 2,
  .p2 16 5 241 2, .s 2, .s 2, .p2 6 10 3 2, .p2 5 2 23 7, .p2 14 5 13 2, .p2 7 2 269 23, .s 1, .s 2, .s 1, .p2 5 2 811 23, .s 2, .p1 29 2 389111, .s 3, .p2 24 13 163 2, .s 3, .s 2, .p2 4 3 409 2, .p2 6 3 7 3, .s 1, .p2 11 2 821 149, .s 1, .s 2, .s 2,
  .s 2, .s 1, .p2 5 2 827 23, .s 1, .p2 8 7 829 2, .p2 4 3 83 2, .p2 54 2 359 3, .p2 10 37 23 2, .s 2, .s 3, .s 3, .p3 5 2 23 19 11, .s 2, .s 1, .p2 5 2 839 23, .s 2, .s 3, .p2 5 2 421 23, .s 2, .p2 6 5 211 2, .p2 4 3 13 2, .s 3, .p2 5 2 11 7, .s 2,
  .s 3, .p3 18 3 61 5 3, .p2 5 2 37 23, .s 1, .p2 5 2 853 23, .p2 4 3 61 2, .s 2, .s 1, .p2 6 5 857 2, .s 1, .p2 5 2 859 23, .s 2, .s 3, .s 1, .p2 4 3 863 2, .p1 8 7 2, .s 3, .s 3, .s 2, .s 3, .s 2, .p2 6 11 3 2, .p3 6 11 67 3 2, .s 2, .p2 4 5 97 2,
  .p2 5 2 23 19, .s 2, .s 1, .p2 7 2 877 23, .p2 5 2 439 23, .s 3, .s 1, .p2 4 3 881 2, .s 1, .s 2, .p2 4 3 23 2, .p2 6 3 59 3, .s 1, .p3 19 2 887 43 7, .s 2, .p2 6 2 127 7, .p2 6 13 89 2, .p2 4 5 3 2, .p2 7 3 223 2, .s 2, .s 3, .s 2, .p1 4 3 2,
  .s 2, .p2 5 2 449 23, .s 2, .s 2, .s 3, .s 2, .s 2, .p2 7 3 113 2, .s 3, .s 1, .p2 6 5 907 2, .p1 29 2 389111, .s 2, .s 1, .p2 5 2 911 23, .p3 10 22 23 3 2, .s 3, .s 2, .s 2, .s 3, .p2 15 2 131 7, .s 1, .s 3, .s 3, .p2 4 5 307 2, .s 2, .s 2,
  .p2 8 13 11 2, .p3 12 13 37 5 2, .s 3, .p2 5 2 103 3, .s 1, .p2 27 2 929 3, .s 3, .s 3, .s 2, .s 3, .s 3, .s 2, .s 1, .p2 16 3 937 2, .s 3, .p2 5 2 313 23, .s 1, .p2 5 2 941 23, .p2 5 2 157 23, .p2 7 2 41 23, .p2 4 3 59 2, .s 3, .s 1,
  .p2 20 2 947 23, .s 3, .s 2, .p2 4 3 5 2, .p2 5 2 317 23, .s 1, .p2 15 2 953 7, .p2 4 7 53 2, .s 2, .p2 3 5 239 2, .p3 5 2 29 23 11, .s 2, .s 2, .s 2, .p1 3 2 31, .p2 8 7 37 2, .p2 3 2 107 3, .p1 43 2 186149, .p2 5 2 193 5, .s 1, .s 2,
  .p2 8 13 11 2, .p1 43 2 186149, .s 1, .p2 10 2 971 23, .p2 7 41 3 2, .p2 15 2 139 7, .p2 5 2 487 23, .p2 4 7 5 2, .s 1, .p2 6 5 977 2, .s 2, .s 2, .p2 5 5 7 5, .p3 14 29 109 3 2, .s 1, .s 2, .p2 4 11 41 2, .p2 5 2 197 5, .p2 4 3 29 2, .s 2,
  .p1 49 2 11543981, .p2 3 2 43 23, .s 1, .p2 10 2 991 23, .p2 12 19 31 2, .s 2, .s 2, .p2 3 7 199 3, .s 1, .s 2, .p2 4 3 499 2, .s 2, .s 2]

def C4 : List Entry := [
  .p2 3 2 13 7, .s 2, .p3 5 2 59 23 17, .s 2, .s 2, .p2 6 11 503 2, .s 2, .s 1, .p2 7 2 1009 23, .p2 5 2 101 5, .p2 3 2 337 3, .s 1, .p2 5 2 1013 23, .s 2, .p3 5 3 29 7 5, .p2 3 5 127 2, .p2 6 5 113 3, .s 1, .p2 5 2 1019 23, .s 1, .p1 3 2 1021,
  .p2 6 5 73 2, .p2 3 2 31 3, .p1 10 17 2, .p3 6 13 41 3 2, .p2 4 11 3 2, .p2 6 5 79 2, .p2 8 13 257 2, .s 2, .s 1, .p1 3 2 1031, .s 1, .s 2, .p2 3 2 47 11, .s 2, .p3 5 2 37 23 7, .s 2, .s 1, .p2 6 5 1039 2, .p2 11 3 149 13, .p2 4 5 347 2,
  .p2 7 2 521 23, .s 2, .s 2, .p1 43 2 186149, .p2 5 2 523 23, .p2 12 13 349 2, .s 1, .p1 3 2 1049, .s 1, .p2 48 5 1051 2, .p2 5 2 263 23, .p2 11 2 13 3, .p2 13 2 1423 31, .s 2, .p1 8 13 2, .p3 14 5 151 7 2, .p1 4 2 23, .p2 18 2 353 3, .s 1,
  .p1 3 2 1061, .s 1, .p1 3 2 1063, .s 2, .s 2, .p1 43 2 186149, .s 2, .s 1, .s 2, .p2 3 2 107 3, .p2 6 2 7 3, .p2 6 5 67 2, .p2 8 31 37 2, .p2 12 5 179 2, .s 2, .p2 6 13 269 2, .s 2, .s 2, .p2 4 3 83 2, .p2 12 17 3 2, .p2 5 2 47 23, .s 2,
  .p2 3 2 19 3, .s 2, .s 2, .s 1, .p2 6 5 1087 2, .s 2, .p2 4 17 11 2, .s 1, .p2 24 17 1091 2, .s 1, .p2 5 2 1093 23, .p2 4 3 547 2, .p2 3 3 73 3, .s 1, .p2 12 11 1097 2, .p3 5 2 61 23 3, .p2 3 2 157 7, .p2 6 31 3 2, .p2 8 17 367 2, .s 1,
  .p2 12 5 1103 2, .s 2, .p2 13 3 1423 29, .p2 8 13 79 2, .p3 7 2 41 23 3, .s 1, .p2 10 2 1109 23, .s 2, .p2 13 2 1423 101, .p2 6 5 139 2, .s 2, .s 2, .p2 4 3 223 2, .s 1, .p2 14 5 1117 2, .s 2, .p2 3 2 373 3, .s 2, .p2 3 2 59 19, .s 1, .s 2,
  .p2 5 2 281 23, .p2 3 2 5 3, .p2 5 2 563 23, .p2 8 19 7 2, .s 1, .p1 3 2 1129, .p2 6 11 113 2, .p2 4 5 29 2, .p2 6 5 283 2, .p2 3 2 103 11, .p2 4 11 3 2, .s 2, .p2 10 11 71 2, .p3 10 6 379 23 3, .p1 3 2 569, .s 2, .s 2, .p3 20 11 163 23 2, .s 2,
  .p3 10 3 127 23 3, .s 2, .s 2, .p2 4 5 191 2, .s 2, .p2 3 2 41 7, .p1 29 2 389111, .s 1, .p2 5 2 1151 23, .s 1, .s 2, .s 2, .p2 4 13 23 2, .p2 8 7 17 2, .p2 8 19 89 2, .s 2, .s 2, .p2 4 3 29 2, .p2 3 2 43 3, .s 1, .p2 4 3 1163 2, .p2 3 2 97 3,
  .s 2, .p3 5 2 53 23 11, .p2 7 2 389 23, .p2 3 5 73 2, .s 2, .s 1, .p2 6 11 1171 2, .p2 5 2 293 23, .p2 7 2 23 17, .p2 11 2 587 149, .s 2, .p2 3 5 7 2, .p2 6 5 107 2, .p3 10 13 31 23 2, .s 2, .s 1, .p1 3 2 1181, .p2 6 2 197 3, .s 2, .p2 3 13 37 2,
  .p2 3 2 79 3, .s 1, .p2 15 2 1187 7, .s 2, .s 2, .p2 3 2 17 7, .p2 5 2 397 23, .s 1, .p2 27 2 1193 3, .s 2, .p2 3 2 239 3, .p2 9 3 23 3, .s 2, .s 2, .p2 5 2 109 23, .s 1, .p2 5 2 1201 23, .p2 6 5 601 2, .p2 3 2 401 3, .p2 3 2 43 7, .s 2,
  .p2 6 2 67 3, .p3 6 10 71 3 2, .p2 3 5 151 2, .s 2, .p2 5 2 11 5, .p3 21 29 173 7 2, .s 1, .p2 5 2 1213 23, .s 2, .p1 6 2 3, .s 1, .s 2, .p3 5 2 29 23 7, .p2 3 2 53 23, .p3 10 22 61 5 2, .p2 3 2 37 3, .s 1, .p2 4 3 1223 2, .p2 9 2 61 3, .s 2,
  .p2 8 7 613 2, .p2 7 3 409 23, .s 1, .p2 6 5 1229 2, .s 1, .p2 8 19 1231 2, .s 2, .p2 8 7 137 2, .p1 3 2 617, .s 2, .s 1, .p2 5 2 1237 23, .p2 32 5 619 2, .p2 3 2 59 7, .s 2, .p2 4 3 73 2, .p2 10 2 23 3, .s 2, .p2 4 3 311 2, .s 2, .p2 3 2 89 7,
  .p3 12 37 43 29 2, .s 1, .p2 8 7 1249 2, .p2 15 2 7 5]

def C5 : List Entry := [
  .p2 4 5 139 2, .p2 8 17 313 2, .p2 4 3 179 2, .s 2, .p1 43 2 186149, .p3 15 11 157 7 2, .s 2, .s 1, .p1 3 2 1259, .s 2, .p2 3 2 97 13, .p2 27 2 631 3, .s 2, .p2 12 5 79 2, .p2 5 2 23 5, .p1 43 2 186149, .p2 5 2 181 7, .p2 8 7 317 2, .p2 4 7 47 2,
  .p2 3 2 127 3, .p2 3 2 41 31, .s 2, .s 2, .s 2, .p2 3 2 5 3, .s 1, .s 2, .s 1, .s 2, .p1 6 13 2, .p2 4 5 61 2, .s 1, .p2 8 17 1283 2, .s 2, .s 2, .p1 3 2 643, .p2 6 5 3 2, .s 1, .s 2, .s 1, .p1 3 2 1291, .p3 30 11 7 3 2, .s 2, .p2 8 19 647 2, .s 2,
  .s 1, .p2 6 5 1297 2, .s 2, .s 2, .s 1, .p1 3 2 1301, .s 1, .p1 3 2 1303, .p2 5 2 163 23, .s 2, .s 1, .p2 10 3 1307 23, .s 2, .p3 6 13 7 3 2, .p2 4 3 131 2, .p2 4 5 23 2, .s 2, .s 2, .p2 20 19 23 2, .p2 7 2 263 23, .p2 4 3 47 2, .p2 8 7 439 2,
  .s 1, .s 2, .s 1, .p2 6 11 1321 2, .s 2, .p2 3 2 7 3, .p2 6 5 331 2, .p2 4 3 53 2, .s 1, .s 2, .s 2, .p2 4 7 443 2, .p2 3 2 19 7, .p2 6 31 11 2, .p2 6 5 3 2, .p2 3 2 43 31, .p2 35 2 23 7, .p3 10 2 89 5 3, .p2 16 3 241 2, .s 2, .p2 5 2 223 23,
  .p3 5 2 103 23 13, .p2 3 13 67 2, .p2 16 5 241 2, .p2 12 13 61 2, .s 2, .s 2, .p2 5 5 269 5, .p2 6 17 673 2, .p2 6 11 449 3, .s 2, .s 2, .s 2, .p2 3 2 193 7, .p3 15 11 13 7 2, .p2 3 3 41 3, .s 2, .p2 3 3 271 3, .p2 14 5 113 2, .s 2, .p2 4 3 97 2,
  .p2 3 2 151 3, .s 1, .p2 6 11 1361 2, .p2 6 2 227 3, .s 2, .p2 8 13 11 2, .p2 6 2 7 3, .s 1, .p2 20 2 1367 23, .s 2, .p2 5 2 37 23, .p3 15 3 137 7 3, .p2 4 5 457 2, .s 1, .p1 3 2 1373, .p2 7 2 229 23, .p2 3 2 11 5, .p2 18 7 3 2, .s 2, .s 2,
  .p2 3 2 197 7, .s 1, .p2 5 2 1381 23, .p2 12 31 691 2, .p2 12 5 461 2, .p2 3 13 173 2, .p2 4 3 277 2, .p2 4 5 23 2, .s 2, .p2 10 19 347 2, .p2 3 5 463 3, .p2 3 2 139 3, .p2 4 3 107 2, .s 2, .p2 3 3 199 7, .s 2, .p3 30 19 7 3 2, .p1 43 2 186149,
  .s 2, .s 1, .s 2, .s 2, .p2 3 2 467 3, .p3 21 5 701 7 2, .p2 3 2 61 23, .p2 8 7 3 2, .s 2, .p2 3 2 37 19, .s 2, .s 1, .p2 5 2 1409 23, .p2 3 2 47 3, .p2 3 2 83 17, .s 2, .p2 3 2 157 3, .s 2, .s 2, .p2 6 13 3 2, .p3 5 2 109 23 13, .s 2, .s 2,
  .p2 6 11 71 2, .p2 20 2 23 7, .s 1, .p1 3 2 1423, .p2 5 11 89 2, .p2 3 2 5 3, .s 1, .p2 20 2 1427 23, .s 1, .s 2, .p2 4 3 23 2, .p2 5 2 53 3, .s 1, .p2 11 2 1433 149, .p2 8 29 239 2, .p2 8 13 41 2, .p2 3 5 359 2, .p2 5 2 479 23, .s 1, .s 2,
  .p1 4 13 2, .p3 10 31 131 23 2, .p2 17 2 2383 103, .p2 7 2 37 13, .p2 3 13 19 2, .p2 3 3 17 3, .s 1, .s 2, .p2 4 3 181 2, .p2 6 2 7 3, .s 1, .p2 8 41 1451 2, .s 1, .p2 12 5 1453 2, .s 2, .p2 12 11 97 2, .p3 5 17 23 7 2, .p3 6 5 47 31 2, .s 1,
  .p2 8 7 1459 2, .p2 17 2 2383 73, .p2 6 3 487 3, .s 2, .p3 12 5 23 7 2, .p2 4 7 61 2, .p2 3 2 293 3, .p2 9 7 733 3, .p2 8 7 163 2, .p2 11 2 367 149, .s 2, .s 1, .p1 3 2 1471, .p2 6 10 3 2, .s 2, .p2 12 5 67 2, .s 2, .p2 4 5 41 2, .s 2,
  .p2 5 2 739 23, .p2 3 2 29 3, .s 1, .p1 3 2 1481, .s 1, .s 2, .s 2, .p2 4 7 3 2, .s 1, .p2 6 5 1487 2, .s 1, .p2 6 5 1489 2, .p2 3 2 149 3, .p2 5 2 71 7, .s 1, .p1 3 2 1493, .p2 9 2 83 3, .p3 6 17 23 3 2, .p3 11 5 149 23 2, .p2 6 2 499 3, .s 1,
  .s 2, .p2 5 2 23 5]

def C6 : List Entry := [
  .p2 3 2 79 19, .p2 8 7 751 2, .s 2, .s 2, .p3 6 13 43 7 2, .p2 3 2 251 3, .p2 6 5 137 2, .p2 32 7 29 2, .s 2, .s 1, .p1 4 2 1511, .p2 13 3 1423 7, .s 2, .p1 3 2 757, .p2 8 7 101 2, .p2 6 17 379 2, .p3 30 13 7 3 2, .s 2, .s 2, .p2 3 11 19 2,
  .p2 6 2 13 3, .s 1, .p1 3 2 1523, .p2 3 2 127 3, .p2 3 2 61 5, .p2 4 3 109 2, .p2 5 2 509 23, .p2 3 5 191 2, .s 2, .s 1, .p2 5 2 1531 23, .p2 8 13 383 2, .s 2, .p2 3 2 59 13, .p2 5 2 307 5, .p1 14 5 2, .p2 8 7 53 2, .s 2, .p2 15 2 7 3,
  .p2 3 29 7 2, .p3 6 11 67 3 2, .s 1, .p1 3 2 1543, .s 2, .p2 4 11 103 2, .p2 9 2 773 3, .p3 6 5 7 3 2, .s 1, .p2 12 5 1549 2, .s 2, .p2 8 7 11 2, .s 1, .s 2, .p2 9 2 61 3, .s 2, .p2 3 5 389 2, .s 2, .s 1, .p2 5 2 1559 23, .s 2, .p2 3 5 223 7, .s 2,
  .p2 5 2 521 23, .s 2, .s 2, .s 1, .p2 5 3 1567 23, .s 2, .s 2, .s 1, .p2 14 5 1571 2, .p2 12 11 131 2, .p2 17 2 2383 11, .p2 5 2 787 23, .p3 7 2 23 7 5, .p2 3 5 197 2, .p3 5 3 83 23 19, .s 1, .s 2, .p2 4 3 79 2, .p2 4 7 31 2, .s 1, .s 2,
  .p2 4 7 23 2, .p2 16 3 317 2, .p2 6 11 61 2, .p2 6 2 23 3, .s 2, .p2 3 2 227 7, .p2 3 7 53 3, .p2 48 5 241 2, .p2 8 7 199 2, .p2 16 7 241 2, .p1 3 2 797, .s 2, .s 1, .s 2, .p2 3 2 47 17, .s 2, .s 1, .p2 10 2 1601 23, .s 2, .p2 3 2 229 7,
  .p2 4 3 401 2, .p2 3 7 107 3, .s 1, .s 2, .s 1, .p2 6 5 1609 2, .p2 6 13 7 2, .p3 15 3 179 7 3, .s 1, .s 2, .s 2, .p3 3 3 19 17 3, .p2 3 5 101 2, .p2 5 5 23 7, .s 1, .p1 4 2 1619, .s 1, .p2 8 7 1621 2, .p2 24 13 811 2, .s 2, .s 2, .p2 4 3 5 2,
  .s 1, .p2 12 11 1627 2, .p3 3 5 37 11 2, .s 2, .p2 6 11 163 2, .p2 3 2 233 7, .p2 6 5 3 2, .p2 14 2 71 23, .s 2, .s 2, .s 1, .p2 12 11 1637 2, .s 2, .p2 8 7 149 2, .p2 4 3 41 2, .p2 3 2 547 3, .s 2, .p3 35 2 53 23 7, .p2 5 2 137 23,
  .p3 14 17 47 7 2, .p1 3 2 823, .p2 5 2 61 3, .p2 8 7 103 2, .p3 6 5 97 3 2, .p2 3 2 5 3, .p2 6 11 127 2, .p2 6 5 59 2, .p2 4 5 29 2, .p2 5 2 827 23, .p2 5 2 331 5, .s 1, .s 2, .p2 4 3 829 2, .p2 3 2 79 7, .s 2, .p2 29 2 389111 151, .s 1,
  .p2 5 2 1663 23, .s 2, .p2 8 13 37 2, .s 1, .s 2, .s 1, .p2 7 2 1669 23, .p2 6 13 167 2, .p2 3 2 557 3, .s 2, .s 2, .s 2, .p2 3 2 67 5, .p2 3 5 419 2, .p2 8 7 43 2, .p1 3 2 839, .p2 3 2 73 23, .p2 4 11 23 2, .p2 5 2 41 23, .p2 6 5 29 2,
  .p2 3 2 17 3, .p2 10 13 421 2, .p2 24 13 337 2, .p2 6 2 281 3, .p2 5 2 241 7, .p2 3 5 211 2, .p2 15 2 563 3, .p2 5 3 13 5, .p3 30 11 89 3 2, .s 1, .p1 3 2 1693, .p2 3 2 11 7, .p2 6 3 113 3, .s 1, .p2 5 2 1697 23, .s 1, .p1 3 2 1699, .s 2,
  .p2 4 15 3 2, .s 2, .p2 5 2 131 23, .s 2, .p3 3 2 31 11 3, .p2 9 3 853 3, .p2 5 2 569 23, .s 1, .s 2, .p2 3 2 19 3, .p2 3 2 59 29, .p2 6 5 107 2, .s 2, .p1 3 2 857, .s 2, .p3 3 5 13 3 2, .p3 7 2 101 23 17, .s 2, .s 2, .s 1, .p1 4 2 1721, .s 1,
  .p2 11 2 1723 149, .p2 4 3 431 2, .p2 8 7 5 2, .p2 10 11 863 2, .p2 6 5 157 2, .p1 4 5 2, .p2 3 3 19 7, .s 2, .p2 6 2 577 3, .s 1, .s 2, .s 2, .s 2, .p2 3 10 7 2, .p2 6 3 193 3, .p2 3 3 79 11, .s 2, .s 1, .p1 3 2 1741, .s 2, .p1 37 2 3961159,
  .p2 17 2 2383 109, .p2 4 3 349 2, .s 1, .p2 5 2 1747 23, .s 2, .p2 4 7 53 2, .p2 6 11 5 2]

def C7 : List Entry := [
  .p2 4 3 103 2, .s 1, .s 2, .p1 3 2 877, .p3 7 2 23 13 3, .p2 6 31 439 2, .s 2, .s 1, .p2 10 2 1759 23, .p2 20 13 23 2, .p2 4 5 587 2, .p2 6 5 881 2, .p1 47 2 7998061, .s 2, .p2 5 3 353 5, .p1 3 2 883, .s 2, .s 2, .s 2, .p2 3 2 59 3, .p2 3 2 23 7,
  .p2 5 2 443 23, .p2 12 5 197 2, .s 2, .p2 5 2 71 5, .s 1, .s 2, .p2 3 5 127 7, .s 2, .p2 3 23 89 2, .p3 15 2 137 7 3, .s 1, .s 2, .p2 3 11 223 2, .s 2, .s 1, .p2 6 5 1787 2, .s 1, .s 2, .s 2, .p2 4 5 199 2, .p1 6 5 2, .p2 3 2 163 11, .p2 5 3 23 13,
  .p3 15 2 359 7 3, .p2 4 3 449 2, .p2 10 3 599 3, .p2 8 17 31 2, .s 2, .s 1, .p2 6 11 1801 2, .p2 12 11 53 2, .p2 3 2 601 3, .p3 3 17 41 11 2, .s 2, .p2 6 11 3 2, .p2 12 11 139 2, .p2 5 13 113 2, .p2 13 2 1423 67, .s 1, .p2 14 5 1811 2,
  .p2 6 5 151 2, .p2 3 2 37 7, .p2 9 2 907 3, .p2 3 3 11 3, .p2 6 11 227 2, .s 2, .s 2, .p2 6 5 107 2, .p2 4 3 23 2, .p2 5 2 607 23, .s 1, .s 2, .s 2, .s 2, .p3 14 5 83 23 2, .p2 16 5 241 2, .p2 3 5 457 2, .p2 4 3 59 2, .s 1, .p1 3 2 1831, .s 2,
  .p2 3 2 47 3, .s 2, .s 2, .p2 3 2 17 3, .s 2, .p2 4 3 919 2, .p2 17 2 2383 613, .p2 7 3 23 2, .p2 26 2 1423 263, .p2 5 2 307 23, .p2 3 3 97 19, .s 2, .s 2, .s 1, .p2 14 5 1847 2, .p3 5 13 23 7 2, .p2 7 2 43 23, .p2 3 2 37 5, .p2 20 2 617 23, .s 2,
  .p2 3 2 109 17, .s 2, .p3 7 3 53 23 7, .p2 3 5 29 2, .p2 7 2 619 23, .p2 10 11 929 2, .s 2, .s 1, .p1 3 2 1861, .p2 12 11 7 2, .p2 7 2 23 3, .p2 42 17 233 2, .p3 10 2 373 23 5, .s 1, .s 2, .p2 5 2 467 23, .p3 7 3 89 23 7, .s 1, .p1 4 2 1871, .s 1,
  .s 2, .p1 3 2 937, .p2 20 2 23 5, .s 1, .p2 8 7 1877 2, .s 1, .p2 6 5 1879 2, .s 2, .p2 6 13 3 2, .p2 5 2 941 23, .p2 15 2 269 7, .p2 3 2 157 3, .p3 6 43 29 3 2, .p2 3 2 41 23, .s 2, .s 1, .s 2, .s 2, .p3 10 2 61 31 23, .p2 6 5 43 2, .s 2,
  .p2 7 2 947 23, .s 2, .p2 6 13 3 2, .p1 43 2 186149, .s 2, .p3 7 2 211 23 13, .s 1, .p2 11 2 1901 149, .p2 9 2 317 3, .s 2, .s 2, .p2 3 2 127 3, .s 1, .p2 5 2 1907 23, .p3 5 7 53 23 3, .s 2, .s 2, .p2 4 5 7 2, .s 1, .p1 4 2 1913, .p2 6 5 3 2,
  .p2 32 7 383 2, .p2 5 2 479 23, .p2 10 2 71 3, .p2 3 2 137 7, .p2 24 13 101 2, .p2 7 11 23 2, .p2 16 3 241 2, .p2 10 11 31 2, .s 2, .p2 6 5 37 2, .p2 3 3 7 5, .p2 6 7 107 3, .p3 7 3 47 41 23, .s 2, .p3 21 5 643 7 2, .s 1, .p2 14 5 1931 2, .s 1,
  .p2 10 2 1933 23, .p2 5 2 967 23, .s 2, .p2 3 5 11 2, .s 2, .p2 8 23 19 2, .p2 6 2 277 7, .p3 5 2 97 23 5, .p2 3 3 647 3, .p2 5 2 971 23, .s 2, .p2 4 11 3 2, .s 2, .p2 3 3 139 7, .p1 43 2 186149, .s 1, .p1 3 2 1949, .s 1, .p1 3 2 1951,
  .p2 14 5 61 2, .p3 5 5 31 7 3, .p1 3 2 977, .p3 6 11 23 3 2, .p2 5 2 163 23, .p3 6 10 103 3 2, .s 2, .s 2, .s 2, .p2 4 3 53 2, .p2 6 2 109 3, .p2 3 2 151 13, .s 2, .s 2, .p1 3 2 983, .p2 5 2 281 7, .p1 16 23 2, .p2 5 2 179 23, .p2 5 2 197 5,
  .p2 4 5 73 2, .s 1, .s 2, .p2 3 2 47 7, .p2 3 2 79 5, .p2 4 5 23 2, .p2 15 2 659 3, .s 1, .s 2, .s 2, .p1 43 2 186149, .s 2, .p2 3 2 661 3, .p2 3 11 31 2, .p2 4 3 397 2, .s 1, .p2 14 5 1987 2, .s 2, .s 2, .p2 12 11 199 2, .p2 48 5 241 2, .s 1,
  .p1 3 2 1993, .s 2, .s 2, .s 1, .p2 8 17 1997 2, .s 1, .s 2, .p2 3 29 5 2]

def C8 : List Entry := [
  .p2 4 5 23 2, .s 1, .s 2, .p2 4 7 167 2, .s 2, .p2 3 2 59 17, .p2 15 2 223 3, .s 2, .p2 3 2 41 7, .s 1, .p1 3 2 2011, .p2 6 5 503 2, .s 2, .s 2, .p2 4 3 31 2, .s 1, .s 2, .p2 14 11 1009 2, .p2 3 2 673 3, .s 2, .p2 3 2 47 43, .p2 9 2 337 3,
  .p2 3 2 17 7, .p2 3 13 23 2, .p2 4 7 3 2, .s 1, .s 2, .s 1, .p2 8 13 2029 2, .p3 5 2 29 7 5, .p2 4 5 677 2, .p2 8 19 127 2, .p3 5 2 107 23 19, .s 2, .p3 3 2 37 11 3, .p2 5 2 509 23, .s 2, .s 1, .p1 3 2 2039, .p2 3 11 3 2, .p2 3 2 157 13, .s 2,
  .s 2, .s 2, .s 2, .p2 6 17 3 2, .p3 6 5 89 3 2, .p1 12 5 2, .s 2, .s 2, .p2 6 2 293 7, .s 1, .p2 5 2 2053 23, .s 2, .p2 3 2 137 3, .p2 3 5 257 2, .s 2, .s 2, .s 2, .p2 3 13 103 2, .p2 3 2 229 3, .s 1, .p2 5 2 2063 23, .s 2, .p2 3 2 59 7,
  .p1 3 2 1033, .p3 12 11 53 3 2, .s 1, .p2 5 2 2069 23, .s 2, .p2 8 17 109 2, .p2 12 17 7 2, .p2 8 7 691 2, .p3 10 11 61 23 2, .s 2, .p2 4 5 173 2, .p3 5 2 67 31 23, .p1 3 2 1039, .p2 5 3 7 3, .s 1, .p1 3 2 2081, .s 1, .s 2, .p2 5 2 521 23,
  .p3 10 3 139 5 3, .s 1, .p2 12 11 2087 2, .s 1, .p1 3 2 2089, .p3 3 2 19 11 3, .p2 4 5 41 2, .p2 12 17 523 2, .p2 18 5 23 3, .p2 28 5 23 2, .p2 3 3 419 3, .p3 15 11 131 7 2, .s 2, .s 1, .s 2, .p2 4 17 5 2, .p2 5 2 191 23, .p2 14 5 1051 2,
  .p2 3 2 701 3, .s 2, .p2 4 3 421 2, .p1 3 2 3, .p2 5 2 43 7, .s 2, .p3 6 10 37 3 2, .s 1, .p2 8 7 2111 2, .s 1, .p2 5 2 2113 23, .p2 4 3 151 2, .p2 3 5 47 3, .p2 6 13 23 2, .p2 8 7 73 2, .s 2, .s 2, .p2 3 13 53 2, .p2 4 5 101 2, .s 2,
  .p3 10 17 193 23 2, .p2 9 2 61 3, .s 2, .p2 9 5 1063 3, .p2 6 2 709 3, .s 1, .p1 3 2 2129, .s 1, .p2 5 2 2131 23, .s 2, .s 2, .s 2, .s 2, .s 1, .p2 5 2 2137 23, .p1 3 2 1069, .p2 4 11 23 2, .s 1, .p1 3 2 2141, .s 1, .p2 8 7 2143 2, .p2 10 11 67 2,
  .s 2, .p2 16 3 241 2, .p2 6 5 113 2, .p2 4 5 179 2, .s 2, .p2 4 3 43 2, .p2 3 2 239 3, .s 1, .s 2, .p2 4 13 359 2, .s 2, .p2 3 5 7 2, .s 2, .p3 14 19 83 13 2, .s 2, .s 1, .p2 11 2 2161 149, .p2 5 2 47 23, .s 2, .p2 3 13 541 2, .p2 4 3 433 2,
  .p2 8 7 19 2, .s 2, .p2 10 19 271 2, .s 2, .s 2, .p2 3 2 167 13, .p2 5 2 181 23, .s 2, .s 2, .s 2, .p1 24 13 2, .s 2, .s 1, .p2 6 5 2179 2, .s 2, .p2 5 2 727 23, .s 2, .p2 4 3 59 2, .p2 3 11 7 2, .p2 5 2 23 5, .p2 4 3 1093 2, .s 2, .p2 10 11 547 2,
  .p2 4 3 199 2, .s 2, .p2 6 2 313 7, .s 2, .p2 4 7 43 2, .p2 11 2 1097 149, .p2 3 2 439 3, .p3 10 13 61 3 2, .p1 7 2 13, .p2 3 2 157 7, .p2 4 7 733 2, .p2 6 17 3 2, .p2 8 7 71 2, .s 1, .p2 5 2 2203 23, .p2 12 5 29 2, .p2 3 2 7 3, .s 1,
  .p2 12 13 2207 2, .p2 7 5 23 2, .s 2, .p2 25 7 12911 5, .p2 13 2 1423 67, .s 1, .s 2, .p2 9 2 61 3, .s 2, .p2 5 2 277 23, .p2 5 2 739 23, .s 2, .p2 4 3 317 2, .s 1, .p2 15 2 2221 7, .p3 14 5 101 23 2, .s 2, .s 2, .s 2, .p3 10 13 53 7 2,
  .p1 37 2 3961159, .p2 8 13 557 2, .p2 5 2 743 23, .p2 3 3 223 3, .p2 4 2 97 23, .s 2, .s 2, .s 2, .p2 6 2 149 3, .s 1, .p2 14 5 2237 2, .s 1, .p1 3 2 2239, .p2 5 11 7 2, .p2 6 2 83 3, .s 1, .p1 3 2 2243, .s 2, .s 2, .p2 5 2 1123 23,
  .p3 12 11 107 7 2, .p2 10 13 281 2, .p2 8 23 173 2, .s 1]

def C9 : List Entry := [
  .p2 6 13 2251 2, .s 2, .p2 5 2 751 23, .p2 6 5 7 2, .s 2, .p2 4 5 47 2, .p3 5 2 61 37 23, .s 2, .s 2, .p2 6 11 113 2, .p2 3 2 19 7, .p2 6 5 3 2, .p2 8 13 73 2, .p2 3 13 283 2, .s 2, .s 1, .s 2, .s 1, .p1 3 2 2269, .p2 3 2 227 3, .p2 8 7 757 2,
  .s 1, .p1 4 2 2273, .s 2, .s 2, .p2 4 3 569 2, .p2 5 2 23 3, .s 2, .p2 3 2 53 43, .s 1, .p1 3 2 2281, .p2 28 3 23 2, .p1 3 2 761, .p2 18 3 571 3, .p2 3 3 457 3, .s 1, .p2 6 5 2287 2, .p2 3 5 13 2, .p2 4 11 109 2, .p2 3 3 229 3, .p2 3 2 79 29, .s 1,
  .p2 5 3 2293 23, .s 2, .p2 8 19 3 2, .s 1, .p2 6 5 2297 2, .p2 4 5 383 2, .p3 22 5 149 11 2, .s 2, .p3 14 15 59 13 2, .s 2, .p2 3 2 47 7, .p1 4 7 2, .p2 8 17 461 2, .p2 5 2 1153 23, .p2 7 2 769 23, .s 1, .p1 3 2 2309, .s 1, .p2 8 7 2311 2,
  .p2 6 5 17 2, .p2 8 7 257 2, .p3 5 2 89 23 13, .p2 4 3 463 2, .p2 9 3 193 3, .s 2, .s 2, .p2 6 2 773 3, .s 2, .p3 18 2 211 61 3, .p2 6 10 3 2, .p2 5 2 101 23, .p2 20 11 23 2, .p2 4 7 31 2, .p1 3 2 1163, .s 2, .p3 5 11 97 23 2, .s 2, .s 2,
  .p2 3 5 7 3, .s 1, .p1 4 2 2333, .p2 3 2 389 3, .s 2, .p2 3 5 73 2, .p3 6 10 41 3 2, .s 1, .p2 12 5 2339 2, .s 1, .p1 3 2 2341, .s 2, .p2 3 3 71 3, .p2 5 2 293 23, .p3 5 3 67 7 5, .s 1, .p2 32 11 2347 2, .p2 5 2 587 23, .s 2, .s 1, .p1 3 2 2351,
  .p2 5 11 7 2, .s 2, .p2 3 2 107 11, .p2 6 11 157 3, .s 1, .s 2, .p2 16 7 241 2, .p2 3 2 337 7, .p2 3 11 59 2, .p2 4 5 787 2, .p2 10 11 1181 2, .s 2, .s 2, .p3 3 3 43 11 3, .p2 5 2 13 7, .s 2, .p2 3 5 37 2, .s 2, .s 1, .p2 11 2 2371 149, .s 2,
  .p2 3 2 113 7, .p2 5 2 1187 23, .p2 3 2 19 5, .s 1, .p2 8 7 2377 2, .s 2, .s 2, .s 1, .p2 14 5 2381 2, .s 1, .s 2, .p2 5 19 149 2, .s 2, .p2 6 17 1193 2, .p2 8 23 11 2, .s 1, .p1 3 2 2389, .p3 14 11 239 23 2, .p2 4 5 797 2, .s 1, .p2 12 5 2393 2,
  .s 2, .p2 3 2 479 3, .p2 3 5 599 2, .s 2, .s 1, .p1 4 2 2399, .s 2, .p1 5 2 7, .s 2, .p2 24 17 3 2, .s 2, .p2 4 3 37 2, .p2 3 2 401 3, .p2 16 3 241 2, .s 2, .p3 10 2 73 23 3, .s 1, .p1 3 2 2411, .p2 6 10 3 2, .p2 24 13 127 2, .p2 4 3 71 2,
  .p2 3 2 7 3, .s 1, .p2 32 19 2417 2, .p2 3 2 31 3, .s 2, .p2 25 2 12911 5, .p2 6 3 269 3, .s 1, .s 2, .p2 3 11 101 2, .p2 3 2 97 5, .p2 18 2 1213 3, .p2 7 2 809 23, .p2 10 11 607 2, .p2 3 2 347 7, .s 2, .p3 3 2 17 13 11, .s 2, .s 2, .s 2, .s 2,
  .s 1, .p2 5 2 2437 23, .p2 3 3 53 23, .s 2, .s 1, .p2 6 13 2441 2, .p2 8 13 11 2, .p2 7 2 349 7, .s 2, .p2 3 5 163 3, .s 1, .p2 6 5 2447 2, .p2 3 5 3 2, .p3 6 5 79 31 2, .p2 3 3 7 5, .p3 6 23 43 3 2, .p2 6 5 613 2, .p3 10 17 223 23 2, .s 2, .s 2,
  .p2 3 5 307 2, .p2 5 3 7 3, .s 1, .p1 3 2 2459, .p2 3 2 41 3, .p2 5 2 107 23, .p2 5 2 1231 23, .s 2, .p2 3 23 7 2, .p3 4 3 29 23 2, .s 1, .s 2, .s 2, .p1 3 2 823, .s 2, .p2 5 2 353 7, .s 1, .p2 10 2 2473 23, .s 2, .p3 4 19 23 5 2, .s 1,
  .p2 6 5 2477 2, .s 2, .s 2, .p2 3 11 31 2, .p1 3 2 827, .p2 16 3 241 2, .p2 5 2 191 23, .s 2, .p3 14 11 71 7 2, .p2 4 3 113 2, .p2 24 23 829 2, .p2 8 7 311 2, .p3 5 3 131 23 19, .p2 3 2 83 3, .p2 3 2 53 47, .s 2, .s 2, .p3 6 5 43 29 2,
  .p2 8 7 499 2, .p2 3 10 3 2, .s 2, .p2 5 2 1249 23, .p2 4 22 7 2, .p2 5 2 23 5]

def C10 : List Entry := [
  .p2 8 13 61 2, .s 1, .p2 15 2 2503 7, .p2 5 2 313 23, .p2 5 2 167 5, .p2 3 3 179 7, .s 2, .p3 10 29 23 3 2, .s 2, .p2 3 5 251 3, .p2 3 2 31 3, .s 2, .p2 24 19 359 2, .s 2, .p2 3 2 503 3, .p2 6 11 37 2, .p2 15 13 839 3, .p2 7 2 1259 23, .s 2, .s 1,
  .p1 3 2 2521, .p2 8 29 97 2, .p2 15 5 29 3, .p2 6 5 631 2, .s 2, .p2 3 2 421 3, .s 2, .p1 4 3 2, .p2 3 7 281 3, .s 1, .p2 5 2 2531 23, .p2 14 5 211 2, .s 2, .p2 5 2 181 7, .p2 4 7 13 2, .p2 5 2 317 23, .s 2, .s 1, .s 2, .s 2, .p2 3 3 11 7, .s 1,
  .p1 3 2 2543, .s 2, .p2 7 2 509 23, .p2 4 3 67 2, .s 2, .s 1, .p2 5 2 2549 23, .s 1, .p1 3 2 2551, .p2 12 31 29 2, .p2 4 5 23 2, .s 2, .p3 12 11 73 7 2, .s 1, .p2 6 5 2557 2, .p1 3 2 1279, .s 2, .s 2, .p2 14 2 197 13, .p2 6 5 3 2, .p2 3 2 233 11,
  .p2 6 5 641 2, .s 2, .p2 8 7 1283 2, .s 2, .p2 24 17 107 2, .s 2, .s 2, .p1 3 2 857, .s 2, .p3 14 11 83 31 2, .p2 3 3 13 3, .p3 7 3 103 23 5, .p2 4 3 23 2, .p2 10 3 859 3, .s 1, .p2 18 5 2579 3, .p2 8 7 43 2, .p2 3 2 89 29, .p2 9 2 1291 3,
  .p2 3 2 7 3, .s 2, .p2 4 3 47 2, .p2 8 7 431 2, .p2 5 2 199 23, .p2 14 11 647 2, .s 2, .s 1, .p1 3 2 2591, .s 1, .s 2, .p2 4 3 1297 2, .p2 3 2 173 3, .p2 6 13 59 2, .p2 5 3 53 7, .p2 3 3 433 3, .p2 8 13 113 2, .s 2, .p2 3 5 17 3, .p2 5 2 1301 23,
  .s 2, .s 2, .p2 7 2 521 23, .p2 9 2 1303 3, .p3 12 13 79 3 2, .s 1, .s 2, .p2 6 11 3 2, .p2 3 2 373 7, .p2 8 7 653 2, .p2 3 5 67 3, .p2 8 7 1307 2, .s 2, .s 1, .p2 7 2 2617 23, .p2 4 3 23 2, .p2 4 7 97 2, .s 1, .p1 3 2 2621, .s 2, .p2 18 2 61 3,
  .p2 22 5 149 2, .p2 10 2 7 5, .p3 9 3 101 61 3, .p3 6 5 71 37 2, .s 2, .s 2, .p3 10 41 263 5 2, .p2 4 5 877 2, .s 1, .p1 3 2 2633, .p2 6 2 439 3, .s 2, .p2 3 5 659 2, .p2 6 2 293 3, .s 2, .s 2, .s 2, .p3 5 2 139 23 19, .s 2, .p2 8 7 881 2,
  .p2 42 11 661 2, .p2 3 2 23 3, .s 1, .p2 6 5 2647 2, .p2 8 17 331 2, .s 2, .s 2, .p3 14 5 241 23 2, .s 2, .p2 8 13 379 2, .s 2, .p2 6 2 59 3, .s 1, .p2 12 11 2657 2, .s 1, .p2 6 5 2659 2, .s 2, .p2 6 2 887 3, .s 1, .s 2, .p2 6 5 3 2,
  .p3 3 2 41 13 3, .p2 4 3 43 2, .p3 14 10 127 7 2, .s 2, .p2 8 43 157 2, .s 1, .p1 3 2 2671, .p2 6 5 167 2, .s 2, .p2 6 5 191 2, .p3 6 17 107 3 2, .s 1, .p2 14 5 2677 2, .p2 3 2 103 13, .p2 3 2 47 3, .p2 14 11 67 2, .p2 58 2 389111 383, .s 1,
  .p2 8 13 2683 2, .p2 6 5 61 2, .p2 4 11 179 2, .s 1, .s 2, .s 1, .p2 21 2 2689 7, .p2 14 17 269 2, .p2 3 2 23 3, .s 1, .s 2, .p2 4 7 449 2, .p2 13 2 1423 7, .p2 5 2 337 23, .p2 8 13 31 2, .s 1, .p2 8 7 2699 2, .p2 3 2 5 3, .p3 27 3 359 73 3, .s 2,
  .p2 4 5 53 2, .p2 3 19 13 2, .s 2, .s 1, .s 2, .p2 3 5 677 2, .p2 4 11 43 2, .s 1, .p1 4 2 2711, .s 1, .p2 14 11 2713 2, .p2 5 2 59 23, .p2 12 11 181 2, .p2 3 2 97 7, .p3 5 2 23 19 13, .s 1, .s 2, .p1 4 3 2, .p2 5 2 907 23, .p2 5 2 1361 23, .s 2,
  .p2 3 2 227 3, .p3 6 31 109 3 2, .p2 8 7 47 2, .s 2, .s 1, .s 2, .s 1, .p2 6 11 2731 2, .p2 9 2 683 3, .p1 3 2 911, .s 2, .p2 4 3 547 2, .p2 4 5 23 2, .p2 12 11 23 2, .s 2, .p2 13 2 1423 83, .s 1, .p2 6 11 2741 2, .s 2, .p2 8 23 211 2, .p1 3 2 7,
  .s 2, .p2 5 2 1373 23, .s 2, .s 1, .p1 37 2 3961159, .p2 4 3 5 2]

def C11 : List Entry := [
  .p2 16 5 241 2, .s 1, .p1 3 2 2753, .p2 13 2 1423 3, .p3 3 2 29 19 3, .p2 3 5 53 2, .s 2, .p2 3 2 197 7, .p2 3 2 89 31, .p2 8 31 5 2, .p2 5 2 251 23, .p2 14 5 1381 2, .p2 4 5 307 2, .s 2, .s 2, .s 1, .p2 14 5 2767 2, .p2 5 11 173 2, .s 2,
  .p2 11 2 277 149, .p2 3 2 163 17, .s 2, .s 2, .p2 6 5 73 2, .s 2, .s 1, .p2 24 13 2777 2, .p2 3 2 463 3, .s 2, .s 2, .p2 5 3 103 3, .p2 6 5 107 2, .p2 19 2 23 11, .p2 7 5 29 2, .s 2, .p3 14 5 199 7 2, .s 2, .s 1, .p2 5 2 2789 23, .s 1,
  .p2 6 11 2791 2, .p2 6 5 349 2, .s 2, .s 2, .p3 5 2 43 23 5, .s 1, .s 2, .s 2, .p1 37 2 3961159, .s 1, .p2 5 2 2801 23, .s 1, .s 2, .p2 4 3 701 2, .p2 16 13 241 2, .p3 6 11 61 3 2, .s 2, .p2 4 5 3 2, .p1 3 2 53, .p2 6 11 281 2, .p2 5 2 937 23,
  .s 2, .p2 17 2 2383 97, .s 2, .p2 3 2 563 3, .p2 10 13 23 2, .p2 6 2 313 3, .s 1, .p1 3 2 2819, .p2 3 3 47 3, .p2 8 17 31 2, .p3 15 3 83 7 3, .p1 3 2 941, .s 2, .s 2, .p2 18 3 157 3, .p3 10 17 257 23 2, .p2 5 3 101 7, .p2 3 7 41 3, .p2 20 2 283 23,
  .p3 5 2 149 23 19, .s 1, .s 2, .p2 3 2 109 13, .s 2, .s 1, .p2 14 5 2837 2, .s 2, .p2 17 2 2383 167, .s 2, .p2 4 5 947 2, .s 1, .p1 4 2 2843, .p2 8 19 79 2, .s 2, .p2 4 3 1423 2, .s 2, .p2 3 5 89 2, .p3 6 10 37 7 2, .s 1, .p1 3 2 2851, .s 2, .s 2,
  .p2 6 5 1427 2, .s 2, .s 1, .p2 10 2 2857 23, .p2 15 2 1429 7, .p2 7 2 953 23, .s 1, .p2 5 2 2861 23, .p2 9 2 61 3, .s 2, .s 2, .p2 4 7 191 2, .p2 5 2 1433 23, .p3 5 3 61 47 23, .p2 3 3 239 3, .p2 13 2 1423 151, .s 2, .p2 3 2 29 3, .p2 5 2 359 23,
  .p2 3 2 17 13, .p2 6 3 479 3, .s 2, .p2 4 3 719 2, .p3 14 5 137 7 2, .s 1, .p1 4 2 2879, .p2 7 11 23 2, .p2 3 2 67 43, .p2 6 5 131 2, .s 2, .p2 6 5 103 2, .p2 3 2 577 3, .s 1, .p2 8 7 2887 2, .s 2, .s 2, .p2 3 2 17 3, .p2 4 3 59 2, .p2 6 5 241 2,
  .p2 3 2 263 11, .s 2, .s 2, .s 1, .p2 32 11 2897 2, .p2 3 2 7 3, .p2 7 2 223 13, .p3 9 2 61 29 3, .p1 3 2 967, .s 1, .p2 12 5 2903 2, .s 2, .p3 21 11 83 7 2, .p2 4 3 1453 2, .p3 5 2 23 19 3, .s 1, .p2 18 2 2909 3, .p2 3 2 97 3, .p2 13 2 1423 71,
  .p2 6 5 7 2, .p2 4 5 971 2, .p2 3 2 47 31, .p3 14 29 53 23 2, .s 1, .s 2, .p1 3 2 1459, .p2 5 2 139 7, .p3 15 11 73 7 2, .p2 3 2 127 23, .p2 8 7 487 2, .p3 20 11 79 23 2, .s 2, .s 2, .s 1, .s 2, .p2 3 5 61 2, .s 2, .s 2, .p2 4 5 977 2,
  .p2 7 3 733 2, .s 2, .p2 3 2 163 3, .p2 3 2 587 3, .p1 47 2 7998061, .s 2, .s 1, .s 2, .p2 12 11 7 2, .p2 5 3 173 23, .p2 5 2 1471 23, .p2 5 2 109 3, .s 2, .p3 4 6 31 23 2, .p2 3 3 491 3, .s 2, .s 2, .p2 6 3 983 3, .p2 3 2 59 5, .p2 4 3 227 2,
  .s 1, .p2 5 2 2953 23, .p2 3 2 211 7, .s 2, .s 1, .s 2, .p2 4 5 29 2, .p2 13 2 1423 269, .p2 8 19 37 2, .p2 4 5 47 2, .s 1, .p1 3 2 2963, .p2 24 17 3 2, .s 2, .p2 56 37 1483 2, .s 2, .s 1, .s 2, .s 1, .p2 8 7 2971 2, .s 2, .s 2, .p1 3 2 1487,
  .p2 3 2 7 5, .p1 16 5 2, .p2 6 5 229 2, .s 2, .p2 5 2 331 3, .p2 3 11 149 2, .p2 5 2 271 23, .s 2, .s 2, .p2 3 23 373 2, .p2 6 2 199 3, .p2 5 2 1493 23, .p3 12 11 103 29 2, .s 2, .p2 3 2 61 7, .s 2, .p2 15 3 997 3, .s 2, .p2 4 3 73 2,
  .p2 3 2 499 3, .s 2, .p2 3 2 107 7, .p2 6 2 37 3, .s 1, .p2 12 5 2999 2, .s 1]

def C12 : List Entry := [
  .p1 3 2 3001, .p2 8 13 79 2, .s 2, .p2 9 2 751 3, .p2 4 3 601 2, .p2 3 2 167 3, .s 2, .p1 4 3 2, .p2 3 3 59 3, .s 1, .p2 15 2 3011 7, .p2 7 11 251 2, .s 2, .s 2, .p2 6 2 67 3, .p2 16 3 241 2, .p2 8 13 431 2, .s 1, .p2 5 2 3019 23, .s 2,
  .p2 6 2 53 3, .s 1, .p2 5 2 3023 23, .s 2, .p2 8 7 11 2, .p2 4 3 89 2, .s 2, .s 2, .p2 24 17 233 2, .p2 4 7 101 2, .p2 5 5 433 7, .p2 5 2 379 23, .p2 3 2 337 3, .s 2, .p2 4 3 607 2, .s 1, .s 2, .p2 3 2 31 7, .s 2, .s 1, .p1 3 2 3041, .s 2,
  .p2 5 2 179 23, .p2 3 13 761 2, .p3 6 17 7 3 2, .p2 10 11 1523 2, .p2 5 2 277 23, .s 1, .p2 5 3 3049 23, .p2 5 2 61 5, .p2 3 2 113 3, .p2 6 5 109 2, .p2 3 2 71 43, .p2 8 13 509 2, .p3 6 11 47 3 2, .p2 3 5 191 2, .s 2, .p1 47 2 7998061, .s 2, .s 1,
  .p2 8 13 3061 2, .p3 30 13 1531 3 2, .p1 3 2 1021, .p2 11 2 383 149, .s 2, .s 1, .s 2, .p2 14 11 13 2, .p2 6 5 3 2, .s 2, .p3 6 11 83 37 2, .p1 7 11 2, .p3 14 11 439 7 2, .p2 8 7 53 2, .p2 3 2 41 3, .p2 3 5 769 2, .s 2, .s 1, .s 2, .p2 6 13 7 2,
  .p2 16 5 241 2, .s 1, .p2 15 2 3083 7, .s 2, .p2 3 2 617 3, .p2 8 13 1543 2, .p2 5 2 7 3, .s 1, .p2 18 2 3089 3, .s 2, .p2 3 2 281 11, .s 2, .p2 4 5 1031 2, .s 2, .p2 6 17 619 2, .p2 3 2 43 3, .p2 13 2 1423 163, .s 2, .s 2, .p2 20 19 23 2,
  .p2 3 2 443 7, .s 2, .p3 14 17 107 29 2, .p2 3 11 97 2, .s 2, .p2 5 2 1553 23, .p2 5 2 239 23, .s 1, .p2 22 2 3109 149, .p2 3 2 311 3, .p2 16 5 241 2, .p2 16 3 389 2, .s 2, .p2 5 3 173 3, .s 2, .p2 6 11 41 2, .p2 6 2 1039 3, .s 1, .s 2, .s 1,
  .p2 22 2 3121 149, .s 2, .p3 30 29 347 3 2, .p2 8 17 11 2, .p1 5 2 5, .p2 6 5 521 3, .p3 5 2 59 53 23, .p2 14 11 23 2, .p2 11 2 149 23, .p2 3 2 313 3, .p2 4 3 101 2, .s 2, .s 2, .s 2, .p3 3 3 19 11 3, .s 1, .s 2, .p2 4 5 523 2, .s 2, .p2 4 3 157 2,
  .p2 10 3 349 3, .p2 8 17 1571 2, .p2 3 2 449 7, .p2 8 7 131 2, .p3 6 13 37 3 2, .p2 3 2 13 11, .p2 6 2 1049 3, .s 2, .s 2, .p2 15 2 7 3, .p2 5 2 137 23, .p2 14 5 197 2, .p1 3 2 1051, .p3 10 11 83 23 2, .s 2, .p2 6 13 263 2, .p1 37 2 3961159, .s 2,
  .p2 11 7 13 3, .p2 14 11 79 2, .p3 6 13 109 29 2, .s 1, .s 2, .s 2, .p2 3 3 211 3, .s 1, .p2 6 5 3167 2, .s 1, .p2 6 5 3169 2, .s 2, .p2 3 2 151 7, .s 2, .p3 5 2 167 23 19, .p1 5 2 23, .p2 8 7 127 2, .p2 5 2 397 23, .s 2, .p2 7 2 227 7,
  .p2 4 3 17 2, .s 1, .p2 14 5 3181 2, .s 2, .p2 18 2 1061 3, .p2 5 11 199 2, .s 2, .s 1, .p2 6 5 3187 2, .p2 10 11 797 2, .s 2, .s 1, .p2 6 11 3191 2, .p2 8 17 19 2, .p2 32 5 103 2, .p1 3 2 1597, .p2 18 5 71 3, .p2 24 13 47 2, .p2 6 5 139 2, .s 2,
  .s 2, .s 2, .p2 8 13 11 2, .s 1, .s 2, .p2 3 7 89 3, .p2 5 5 641 5, .p2 6 11 229 2, .p2 5 2 1069 23, .s 1, .s 2, .s 2, .p2 3 5 19 13, .p3 5 2 73 23 11, .p3 7 3 23 7 3, .s 2, .p2 18 2 643 3, .s 1, .p2 6 5 3217 2, .p2 10 11 1609 2, .p2 4 7 37 2,
  .s 1, .p2 21 2 3221 7, .p2 53 3 1285069 3, .p1 37 2 3961159, .s 2, .p2 3 3 43 3, .p2 9 2 1613 3, .p2 6 3 461 7, .s 1, .p2 7 2 3229 23, .s 2, .p2 3 7 359 3, .s 2, .p2 3 3 61 53, .s 2, .s 2, .p2 4 3 809 2, .s 2, .s 2, .p3 5 2 79 41 23, .s 2,
  .p2 10 3 463 7, .p2 5 2 1621 23, .p2 3 2 47 3, .p2 7 3 811 2, .p2 4 3 59 2, .p2 4 5 541 2, .s 2, .p2 4 3 29 2, .s 2, .s 1]

def C13 : List Entry := [
  .p1 3 2 3251, .s 1, .p2 5 2 3253 23, .p2 15 2 1627 7, .s 2, .s 1, .p2 21 2 3257 7, .s 1, .p2 5 2 3259 23, .s 2, .p2 4 5 1087 2, .p2 8 13 233 2, .p2 3 2 251 13, .p3 5 13 23 17 2, .p2 3 5 653 3, .p2 3 2 71 23, .p2 12 19 3 2, .p2 8 13 43 2,
  .p2 3 2 467 7, .s 1, .p2 24 13 3271 2, .p2 8 7 409 2, .s 2, .s 2, .p2 3 2 131 5, .p2 3 2 7 3, .s 2, .p2 4 3 149 2, .s 2, .s 2, .p2 6 11 193 2, .p2 6 2 547 3, .p2 5 2 67 7, .p2 9 2 821 3, .p2 3 3 73 3, .p2 8 7 53 2, .s 2, .p2 3 5 137 2,
  .p3 3 2 23 13 11, .p2 32 17 47 2, .p2 10 3 1097 3, .p2 6 5 823 2, .p3 5 2 89 37 23, .p2 8 14 3 2, .p2 3 2 659 3, .p2 5 11 103 2, .p2 5 2 157 7, .s 1, .p2 6 5 3299 2, .s 1, .p2 8 7 3301 2, .p3 5 2 127 23 13, .s 2, .p2 6 5 59 2, .p2 3 2 661 3, .s 1,
  .p2 5 2 3307 23, .s 2, .p2 12 5 1103 2, .p2 6 31 331 2, .p3 10 2 43 23 7, .s 1, .p2 12 5 3313 2, .s 2, .s 2, .p2 3 5 829 2, .s 2, .s 1, .s 2, .p2 32 11 83 2, .p2 18 2 61 3, .s 1, .p1 4 2 3323, .s 2, .s 2, .p1 3 2 1663, .p2 24 29 1109 2, .s 1,
  .p1 3 2 3329, .s 1, .p1 3 2 3331, .p2 10 11 7 2, .p2 4 5 101 2, .p2 5 2 1667 23, .p3 6 11 29 3 2, .p2 8 7 139 2, .p2 16 3 241 2, .p2 4 3 1669 2, .p2 18 2 61 3, .p3 9 2 167 61 3, .p2 3 2 257 13, .s 1, .s 2, .p3 9 5 61 23 3, .p2 5 2 223 5, .s 1,
  .s 2, .p2 8 17 3 2, .p2 6 5 197 2, .p2 3 2 67 5, .p1 3 2 1117, .s 2, .s 2, .p2 3 2 43 3, .p3 5 3 61 23 5, .p2 20 2 839 23, .p2 6 2 373 3, .s 1, .p2 10 2 3359 23, .s 1, .p1 3 2 3361, .p2 5 2 41 23, .s 2, .s 2, .s 2, .p2 9 2 61 3, .s 2, .s 2,
  .p2 11 2 1123 149, .s 1, .p2 15 2 3371 7, .s 1, .s 2, .p2 4 3 241 2, .s 2, .p2 3 5 211 2, .s 2, .p2 4 5 563 2, .s 2, .p2 3 17 13 2, .p2 3 3 7 3, .p2 13 2 1423 89, .p2 5 2 199 23, .p2 3 2 47 3, .p2 11 2 677 149, .p2 9 3 1693 3, .p2 7 2 1129 23,
  .s 1, .p2 18 3 3389 3, .s 1, .p1 3 2 3391, .s 2, .p3 5 2 29 23 3, .s 2, .p2 6 2 97 7, .p2 4 5 283 2, .p3 12 17 79 43 2, .s 2, .p2 3 2 103 3, .p3 7 3 23 5 2, .p2 3 2 179 19, .s 2, .p3 5 2 83 41 23, .p2 4 3 23 2, .p1 37 2 3961159, .s 1, .s 2,
  .p2 3 5 71 2, .s 2, .p3 3 2 31 11 3, .p2 4 5 379 2, .s 1, .p1 3 2 3413, .s 2, .p2 3 3 683 3, .p3 11 5 149 61 2, .s 2, .p2 8 13 1709 2, .p2 3 2 263 13, .p2 12 22 3 2, .p2 6 13 311 2, .s 2, .s 2, .p2 26 11 1423 2, .p2 4 3 137 2, .p2 6 7 571 3,
  .p2 17 2 2383 23, .p2 10 13 857 2, .p2 6 5 127 3, .p1 3 2 7, .p2 3 2 73 47, .s 1, .s 2, .p3 15 2 101 7 3, .p2 4 11 229 2, .p2 14 5 859 2, .p2 8 13 491 2, .p2 8 7 191 2, .p2 3 2 181 19, .s 2, .p3 15 2 37 7 3, .s 2, .s 2, .s 2, .p2 13 2 1423 53,
  .p2 6 11 1723 2, .s 2, .s 1, .p2 5 2 3449 23, .p2 4 7 23 2, .p3 5 2 29 23 7, .p2 6 5 863 2, .p2 4 5 1151 2, .p2 24 13 157 2, .p2 6 11 691 2, .s 1, .p2 6 5 3457 2, .p3 5 6 23 19 7, .p2 4 7 1153 2, .s 1, .p1 3 2 3461, .s 1, .p2 5 2 3463 23, .s 2,
  .p2 6 5 7 3, .s 1, .p2 54 3 3467 3, .s 1, .s 2, .p2 6 11 347 2, .p2 3 2 89 3, .p2 21 10 7 2, .p2 20 2 151 23, .p2 8 13 193 2, .s 2, .p2 6 17 79 2, .s 2, .p1 37 2 3961159, .s 2, .p2 12 13 29 2, .p1 3 2 59, .p2 10 11 1741 2, .p2 4 5 3 2, .s 2, .s 2,
  .p2 9 3 83 3, .s 2, .p2 8 17 109 2, .s 2, .s 1, .p1 4 2 3491, .p2 6 5 3 2, .s 2, .s 2, .p3 21 11 233 7 2, .p3 3 5 23 19 2, .p3 15 3 269 7 3, .s 1, .p2 5 2 3499 23, .p2 4 3 5 2]

def C14 : List Entry := [
  .p2 3 2 389 3, .p3 9 3 103 61 3, .p2 8 7 113 2, .p2 8 7 73 2, .s 2, .p2 5 2 1753 23, .p2 6 2 167 3, .p2 8 7 877 2, .p2 3 2 29 11, .s 1, .p2 6 11 3511 2, .p2 10 11 439 2, .s 2, .p2 3 2 251 7, .p2 8 7 37 2, .s 1, .p2 6 5 3517 2, .p1 3 2 1759, .s 2,
  .s 2, .p2 4 3 503 2, .p2 6 2 587 3, .p2 5 2 271 23, .p2 27 3 881 3, .p2 4 11 47 2, .s 1, .s 2, .s 1, .s 2, .p2 12 11 353 2, .p3 5 2 107 23 11, .s 1, .s 2, .p2 8 13 31 2, .p2 3 3 101 7, .p2 14 5 13 2, .p2 45 2 23 3, .s 1, .p1 3 2 3539, .s 1,
  .p2 6 31 3541 2, .s 2, .p2 4 5 1181 2, .p2 42 37 443 2, .s 2, .s 1, .p1 37 2 3961159, .p2 3 5 887 2, .p3 10 2 13 7 3, .s 2, .p2 4 3 67 2, .p2 7 11 37 2, .p3 3 2 19 17 11, .s 2, .p2 3 2 79 3, .s 1, .s 2, .s 1, .p2 11 2 3559 149, .p2 14 11 89 2,
  .p1 3 2 1187, .p2 6 5 137 2, .s 2, .p2 3 19 3 2, .p2 12 13 23 2, .p2 9 5 1783 3, .p3 10 2 41 29 3, .p2 5 17 223 2, .p3 5 2 83 43 23, .s 1, .p1 3 2 3571, .p2 12 11 47 2, .p2 3 2 397 3, .p1 3 2 1787, .p3 5 2 23 13 5, .p2 9 2 149 3, .p2 7 2 73 7,
  .p1 3 2 1789, .p1 3 2 1193, .s 1, .p1 3 2 3581, .s 1, .p2 7 2 3583 23, .s 2, .p2 3 3 239 3, .p2 3 2 163 11, .p3 21 5 211 7 2, .s 2, .s 2, .s 2, .p2 3 2 7 3, .s 1, .p2 5 2 3593 23, .s 2, .p2 7 2 719 23, .p2 4 3 31 2, .p2 8 17 11 2, .s 2,
  .p2 3 2 61 59, .p3 5 13 5 3 2, .p2 5 2 277 23, .p2 15 5 1801 7, .p1 3 2 1201, .p3 10 19 53 23 2, .p3 30 2 103 7 3, .s 1, .p2 8 13 3607 2, .p2 3 5 41 2, .p2 5 2 401 3, .p2 11 2 149 19, .p2 3 2 157 23, .s 1, .p2 16 3 3613 2, .p2 12 5 139 2,
  .p2 3 2 241 3, .s 1, .p2 5 2 3617 23, .p2 3 3 67 3, .s 2, .p2 4 3 181 2, .p2 8 19 71 2, .s 1, .p1 4 2 3623, .p1 37 2 3961159, .p3 10 2 29 23 5, .p2 3 3 37 7, .s 2, .p2 3 5 907 2, .p2 24 17 191 2, .s 1, .p2 5 2 3631 23, .p2 12 13 227 2,
  .p2 4 5 173 2, .p2 3 2 79 23, .p2 14 11 727 2, .s 1, .p2 10 2 3637 23, .s 2, .s 2, .p2 3 17 7 2, .p2 4 3 331 2, .s 1, .s 2, .p2 12 5 911 2, .s 2, .p1 3 2 1823, .p2 5 2 521 7, .s 2, .p2 8 17 89 2, .p3 6 19 73 3 2, .p1 3 2 1217, .s 2, .p2 32 5 281 2,
  .s 2, .s 2, .p2 40 19 457 2, .p2 5 2 53 23, .s 1, .p1 3 2 3659, .p2 3 2 61 3, .p2 5 2 523 7, .p2 8 7 1831 2, .p2 4 5 37 2, .p2 6 5 229 2, .s 2, .p2 3 2 47 3, .p2 5 2 193 23, .p2 3 2 131 7, .p2 5 2 1223 23, .s 1, .p2 6 11 3671 2, .s 1, .p1 3 2 3673,
  .s 2, .p2 13 2 1423 7, .s 1, .p2 6 5 3677 2, .p2 12 5 613 2, .p2 6 5 283 2, .s 2, .p2 4 5 409 2, .p3 21 5 263 7 2, .p3 5 2 127 29 23, .p2 6 5 307 2, .p3 3 2 67 11 3, .p2 6 11 97 2, .p2 16 5 1229 2, .s 2, .p2 3 3 31 7, .s 1, .p2 11 2 3691 149, .s 2,
  .p1 3 2 1231, .s 2, .s 2, .s 1, .s 2, .p2 5 2 43 23, .p2 3 2 137 3, .s 1, .p1 4 2 3701, .p2 7 2 617 23, .s 2, .s 2, .p3 6 23 19 3 2, .p2 8 7 109 2, .s 2, .s 1, .s 2, .s 2, .p2 8 7 1237 2, .p2 6 5 29 2, .s 2, .s 2, .p2 3 2 743 3, .p2 4 3 929 2,
  .s 2, .s 1, .p2 12 5 3719 2, .p3 10 37 31 3 2, .p1 3 2 61, .s 2, .p3 14 11 73 23 2, .p3 9 11 61 7 3, .p2 11 2 149 5, .s 1, .s 2, .p2 8 7 233 2, .p1 37 2 3961159, .s 2, .p2 4 3 41 2, .s 1, .p2 20 2 3733 23, .p2 6 5 1867 2, .p2 3 2 83 3,
  .p2 9 5 467 3, .s 2, .s 1, .p2 8 7 3739 2, .p3 5 2 23 17 5, .p3 6 17 43 3 2, .s 2, .s 2, .p2 4 7 23 2, .p2 3 2 107 7, .p2 9 2 1873 3, .p2 28 2 1249 23, .p2 3 5 937 2, .s 2, .s 2]

def C15 : List Entry := [
  .p3 6 37 31 11 2, .p3 5 3 67 23 7, .s 2, .p2 12 5 1877 2, .s 2, .p2 3 3 313 3, .p2 16 3 17 2, .p2 4 3 1879 2, .s 2, .s 1, .p1 3 2 3761, .s 2, .s 2, .p2 9 2 941 3, .p3 15 2 251 7 3, .s 1, .p2 6 5 3767 2, .s 1, .p1 3 2 3769, .s 2, .p2 5 2 419 3,
  .s 2, .p2 4 5 7 2, .p3 5 2 37 23 17, .p2 24 13 151 2, .p2 3 5 59 2, .p2 6 2 1259 3, .s 1, .s 2, .p2 4 13 3 2, .p2 3 2 199 19, .p2 8 13 61 2, .s 2, .p3 5 13 43 23 2, .s 2, .p3 10 13 631 3 2, .p2 7 2 541 7, .p2 5 2 947 23, .p2 3 2 421 3,
  .p2 7 2 379 23, .p2 3 2 223 17, .s 1, .s 2, .p2 6 5 271 2, .s 2, .s 1, .s 2, .s 2, .p2 3 2 131 29, .p3 3 11 19 5 2, .p3 10 2 181 7 3, .s 1, .p1 3 2 3803, .s 2, .p2 12 11 761 2, .p2 6 13 173 2, .s 2, .s 2, .p2 3 2 293 13, .p2 3 2 127 3,
  .p2 3 2 103 37, .p2 5 2 953 23, .s 2, .p2 6 5 1907 2, .p2 6 2 109 7, .p2 3 2 53 3, .p2 6 5 347 2, .p2 36 7 23 2, .p3 10 2 67 23 3, .s 1, .p2 5 2 3821 23, .s 1, .s 2, .p2 5 11 239 2, .s 2, .p1 3 2 1913, .p3 6 5 89 43 2, .s 2, .p2 8 17 547 2, .s 2,
  .p2 6 2 1277 3, .s 1, .p2 14 11 3833 2, .p2 18 2 71 3, .s 2, .p2 4 3 137 2, .p2 20 2 1279 23, .p2 8 13 101 2, .p2 3 2 349 11, .p2 10 17 3 2, .p2 11 2 167 23, .p2 8 29 113 2, .s 2, .p2 3 11 31 2, .p2 18 3 769 3, .s 1, .p2 6 5 3847 2, .s 2, .s 2,
  .s 1, .p1 4 2 3851, .s 1, .p2 12 5 3853 2, .p2 4 3 47 2, .p2 27 7 359 3, .p2 3 5 241 2, .s 2, .s 2, .p2 3 2 227 17, .s 2, .p2 8 7 11 2, .s 1, .p2 5 2 3863 23, .s 2, .s 2, .p2 4 3 1933 2, .s 2, .p2 3 5 967 2, .s 2, .p2 4 7 43 2, .p2 3 2 79 7,
  .p2 10 29 11 2, .p3 30 13 1291 3 2, .p2 7 3 149 13, .s 2, .s 1, .p2 6 5 3877 2, .p2 3 2 277 7, .s 2, .s 1, .p2 6 19 3881 2, .s 2, .p2 48 5 353 2, .p2 4 3 971 2, .s 2, .p2 3 2 67 29, .p2 5 2 23 13, .s 1, .s 2, .p2 14 11 389 2, .p2 5 2 1297 23,
  .p2 5 2 139 7, .p2 3 2 229 17, .p2 3 2 59 3, .s 2, .p2 4 3 487 2, .s 2, .s 2, .p2 5 3 557 7, .s 2, .p2 8 13 83 2, .p2 6 5 1951 2, .p1 3 2 1301, .p2 3 11 61 2, .p2 48 13 241 2, .s 1, .p2 5 2 3907 23, .p2 3 5 977 2, .p2 6 2 1303 3, .s 1,
  .p2 10 2 3911 23, .s 2, .s 2, .s 2, .p2 3 3 29 3, .s 1, .s 2, .s 1, .s 2, .p2 5 13 7 2, .p1 3 2 1307, .s 1, .s 2, .p2 3 2 109 3, .s 2, .p2 3 2 151 13, .p2 16 5 241 2, .s 1, .p2 8 13 3929 2, .s 1, .p2 14 5 3931 2, .p2 27 2 983 3, .p2 7 2 23 19,
  .p2 9 5 281 3, .s 2, .p2 3 5 41 2, .p2 8 7 127 2, .s 2, .p2 6 3 101 3, .s 2, .p3 14 5 563 7 2, .s 1, .p2 14 11 3943 2, .p2 8 7 29 2, .p2 3 3 263 3, .s 1, .p2 12 11 3947 2, .p3 14 11 47 7 2, .s 2, .p2 4 3 79 2, .p2 5 2 439 3, .s 2, .s 2,
  .p2 3 3 659 3, .p2 5 2 113 7, .p2 5 2 43 23, .p2 5 2 1319 23, .s 2, .p2 8 7 107 2, .p2 4 41 23 2, .p2 5 2 233 23, .s 2, .p2 4 5 1321 2, .p2 7 3 991 2, .p3 3 2 61 13 3, .s 1, .p2 6 5 3967 2, .s 2, .s 2, .p2 8 7 397 2, .p2 8 13 19 2, .p2 8 7 331 2,
  .p2 3 2 137 29, .p2 5 2 1987 23, .s 2, .p2 3 2 71 7, .p2 8 7 97 2, .p2 3 2 17 3, .p2 3 2 173 23, .p2 5 2 199 5, .p2 4 5 1327 2, .s 2, .p2 18 2 569 3, .s 2, .p2 3 2 797 3, .p2 6 17 1993 2, .p2 32 7 443 2, .s 1, .s 2, .p2 3 2 7 3, .p2 5 2 307 23,
  .p2 12 11 499 2, .p1 3 2 11, .s 2, .s 2, .p2 4 5 37 2, .s 2, .p1 3 2 1999, .p2 3 2 43 31, .s 1]

def C16 : List Entry := [
  .p2 27 3 4001 3, .s 1, .p2 7 2 4003 23, .s 2, .p2 6 3 89 3, .s 1, .p2 5 2 4007 23, .p2 12 5 167 2, .p2 5 2 211 23, .p2 5 2 401 5, .p3 20 13 191 23 2, .s 1, .p1 3 2 4013, .s 2, .p3 6 19 73 3 2, .p2 4 3 251 2, .p2 8 29 103 2, .s 1, .s 2, .s 1,
  .p2 10 2 4021 23, .p2 5 2 2011 23, .s 2, .p2 9 2 503 3, .s 2, .s 1, .p2 5 2 4027 23, .p3 3 5 53 19 2, .s 2, .p3 3 2 31 13 3, .p2 3 2 139 29, .s 2, .p3 5 2 109 37 23, .p1 3 2 2017, .p2 8 7 269 2, .p2 14 5 1009 2, .p2 6 5 367 2, .p2 4 5 673 2,
  .p2 5 2 577 7, .p2 12 11 101 2, .p2 6 2 449 3, .p2 32 7 47 2, .p2 11 2 311 13, .p2 4 19 337 2, .s 2, .p2 5 2 17 7, .p2 16 5 241 2, .s 1, .s 2, .s 1, .p1 3 2 4051, .p2 5 2 1013 23, .p2 4 5 193 2, .p2 8 7 2027 2, .p2 3 2 811 3, .s 1, .s 2,
  .p2 12 5 2029 2, .p2 3 2 41 3, .s 2, .p3 6 11 131 31 2, .p2 5 2 677 23, .p3 10 2 239 23 17, .p2 5 11 127 2, .s 2, .p2 3 2 107 19, .s 2, .p2 3 2 113 3, .p2 7 2 313 13, .p3 3 2 37 11 3, .p3 21 2 59 23 7, .s 1, .p2 14 11 4073 2, .s 2, .p2 6 11 163 2,
  .p1 3 2 1019, .s 2, .s 1, .p1 4 2 4079, .p2 6 23 3 2, .p3 6 13 53 7 2, .p2 6 5 157 2, .p2 5 2 1361 23, .s 2, .s 2, .p2 18 3 227 3, .p2 8 13 67 2, .p2 4 3 73 2, .p2 3 2 47 29, .s 1, .p1 3 2 4091, .s 1, .p2 14 17 4093 2, .s 2, .p3 10 2 7 5 3,
  .p1 3 5 2, .p2 6 5 241 2, .s 1, .s 2, .p2 4 3 41 2, .p2 6 3 1367 3, .p3 21 10 293 7 2, .s 2, .p2 4 13 3 2, .p2 3 2 821 3, .p2 6 11 2053 2, .p2 13 2 1423 37, .p2 32 5 79 2, .p2 3 2 587 7, .s 1, .p1 3 2 4111, .s 2, .s 2, .s 2, .p2 6 11 823 2,
  .p1 3 2 7, .s 2, .p2 4 3 71 2, .p2 6 5 1373 3, .p2 14 17 103 2, .p2 24 17 317 2, .s 2, .s 2, .p1 3 2 1031, .p2 8 17 5 2, .s 1, .p2 10 2 4127 23, .s 1, .p2 6 5 4129 2, .p2 4 3 59 2, .p2 14 5 3 2, .s 1, .p1 3 2 4133, .p2 6 5 3 2, .s 2, .p2 3 5 47 2,
  .s 2, .s 1, .p1 4 2 4139, .p2 5 2 23 3, .p3 5 2 101 41 23, .s 2, .p2 5 2 1381 23, .p2 3 31 7 2, .p2 4 3 829 2, .p2 4 5 691 2, .s 2, .p2 20 11 23 2, .s 2, .p2 3 2 83 5, .p2 3 2 593 7, .s 1, .p1 3 2 4153, .p3 6 5 67 31 2, .s 2, .s 1,
  .p2 12 11 4157 2, .s 1, .s 2, .p2 6 11 3 2, .p2 3 2 73 3, .p2 5 2 2081 23, .p2 3 2 181 23, .p2 12 5 347 2, .s 2, .p1 3 2 2083, .p2 7 2 463 23, .p2 3 5 521 2, .s 2, .p2 6 3 139 3, .p2 8 13 97 2, .s 2, .s 2, .p1 3 2 2087, .p2 12 11 167 2, .s 1,
  .p2 16 3 4177 2, .p2 5 2 2089 23, .s 2, .p3 3 23 19 11 2, .p2 4 3 113 2, .p2 6 5 3 2, .s 2, .s 2, .p2 3 5 31 3, .p2 5 3 23 7, .p3 15 2 79 53 7, .p2 5 2 349 23, .s 2, .p2 3 2 419 3, .p2 6 11 127 3, .s 2, .p2 4 3 599 2, .p2 4 7 233 2,
  .p2 12 13 839 2, .p1 3 2 1049, .p2 28 2 1399 23, .p1 3 2 2099, .p3 4 3 23 19 2, .s 1, .p1 3 2 4201, .p3 10 13 191 23 2, .p2 5 2 467 3, .p2 5 2 1051 23, .p2 24 17 29 2, .p2 5 2 701 23, .p2 6 2 601 7, .p2 5 11 263 2, .p2 7 2 61 23, .s 1,
  .p1 4 2 4211, .s 2, .s 2, .p2 19 2 43 7, .s 2, .s 1, .s 2, .s 1, .p1 3 2 4219, .s 2, .p2 3 3 67 3, .p2 5 2 2111 23, .p2 4 3 103 2, .s 2, .p2 6 11 13 2, .p1 3 2 2113, .s 2, .s 1, .p1 3 2 4229, .s 1, .p2 10 2 4231 23, .p2 21 5 23 2, .p2 4 5 83 2,
  .p2 8 19 73 2, .s 2, .p2 14 5 353 2, .p2 5 2 223 23, .p2 8 7 163 2, .s 2, .s 1, .p2 42 5 4241 2, .s 1, .s 2, .p2 6 5 1061 2, .p2 3 3 283 3, .p2 16 3 241 2, .s 2, .p2 3 2 59 3, .s 2, .s 2]

def C17 : List Entry := [
  .p2 3 2 109 3, .s 1, .p2 11 2 4253 149, .p2 3 2 709 3, .s 2, .p2 8 13 19 2, .p3 5 3 43 23 3, .s 1, .s 2, .s 1, .p1 3 2 4261, .p2 21 5 2131 2, .p2 3 3 29 7, .s 2, .p2 12 11 853 2, .p2 5 3 79 3, .s 2, .s 2, .p2 5 2 1423 23, .s 1, .p2 15 2 4271 7,
  .s 1, .p2 8 7 4273 2, .p2 5 2 2137 23, .p2 3 5 5 3, .p2 5 2 1069 23, .p3 6 5 47 7 2, .s 2, .p3 10 29 389 23 2, .p2 20 11 23 2, .p1 3 2 1427, .s 1, .s 2, .p2 3 2 7 3, .s 2, .p1 3 2 2143, .p2 6 5 1429 3, .s 1, .p2 6 5 4289 2, .p2 4 7 23 2,
  .p2 16 3 613 2, .p3 6 5 37 29 2, .p2 4 5 3 2, .p2 3 2 113 19, .p2 6 11 859 2, .s 1, .p2 5 2 4297 23, .p2 12 5 307 2, .s 2, .p2 3 2 43 5, .p2 8 7 11 2, .p2 8 7 239 2, .p2 3 2 331 13, .p2 3 13 269 2, .p3 30 19 7 3 2, .p1 3 2 2153, .p3 28 3 73 23 2,
  .s 2, .p3 6 5 139 31 2, .p2 4 3 431 2, .p2 3 5 479 3, .p2 5 2 23 7, .p2 12 5 227 2, .p2 3 2 719 3, .s 2, .p2 4 3 83 2, .p2 20 2 1439 23, .p2 12 5 127 2, .s 2, .s 2, .p2 24 13 149 2, .p2 6 5 2161 2, .p2 3 2 131 3, .p2 5 3 47 23, .s 2, .s 1,
  .p2 8 7 4327 2, .p2 14 11 541 2, .p2 3 2 37 3, .p2 3 2 433 3, .p2 3 2 71 61, .s 2, .s 2, .p2 8 7 197 2, .p2 13 2 1423 17, .s 1, .s 2, .s 1, .p2 5 2 4339 23, .s 2, .p2 4 5 1447 2, .p3 15 3 167 7 3, .s 2, .p2 3 11 181 2, .s 2, .p2 25 2 12911 79,
  .p2 5 5 23 3, .s 1, .p2 6 5 4349 2, .p3 3 6 29 5 3, .p2 8 7 229 2, .p2 5 11 23 2, .s 2, .p2 3 2 311 7, .p2 4 3 67 2, .s 1, .p2 5 2 4357 23, .s 2, .p1 3 2 1453, .p2 14 11 109 2, .p2 3 2 89 7, .s 1, .p2 8 17 4363 2, .p1 3 2 1091, .s 2,
  .p3 10 11 59 37 2, .p2 6 5 397 2, .p2 4 5 23 2, .p2 6 5 257 2, .p2 5 7 23 5, .p3 10 2 47 31 3, .s 1, .s 2, .p1 3 3 3, .p2 5 5 7 5, .p2 4 3 547 2, .p2 6 2 1459 3, .p2 3 2 199 11, .s 2, .p2 6 11 3 2, .p2 5 2 337 23, .p2 32 11 313 2, .p2 3 3 487 3,
  .p2 3 11 137 2, .p2 8 7 877 2, .p2 6 11 3 2, .p2 13 2 1423 107, .p2 8 19 1097 2, .s 2, .s 1, .p2 5 2 4391 23, .p3 7 11 61 23 2, .p2 5 2 191 23, .p2 4 3 13 2, .p2 5 2 293 5, .s 1, .s 2, .p2 12 5 733 2, .p1 37 2 3961159, .s 2, .p2 4 5 163 2, .s 2,
  .s 2, .p2 8 7 367 2, .p2 3 2 881 3, .p1 3 2 2203, .s 2, .s 1, .s 2, .p2 6 2 7 3, .p2 3 2 401 11, .p2 40 19 1103 2, .s 2, .p2 6 5 2207 2, .p2 3 5 883 3, .p2 3 11 3 2, .p2 7 2 631 7, .s 2, .p2 4 7 491 2, .s 1, .p2 20 2 4421 23, .s 1,
  .p1 37 2 3961159, .p2 3 2 79 7, .p3 6 11 59 3 2, .p2 5 2 2213 23, .p3 15 3 233 7 3, .s 2, .s 2, .s 2, .p2 26 2 1423 211, .p2 6 5 277 2, .p3 3 3 31 13 11, .s 2, .s 2, .p2 4 3 1109 2, .p2 17 3 2383 3, .p1 47 2 7998061, .s 2, .s 1, .p2 15 3 4441 7,
  .p2 12 11 2221 2, .p2 7 2 1481 23, .s 2, .s 2, .s 1, .p2 6 5 4447 2, .s 2, .p2 4 11 1483 2, .s 1, .p2 6 19 4451 2, .p3 10 13 53 7 2, .p2 3 2 73 61, .p2 6 5 131 2, .s 2, .s 1, .p2 21 2 4457 7, .s 2, .p1 3 2 7, .p2 6 11 223 2, .p2 14 5 1487 2, .s 1,
  .p2 8 7 4463 2, .s 2, .p3 24 23 47 3 2, .p2 3 3 29 7, .s 2, .p2 5 2 1117 23, .p2 3 2 109 41, .p2 3 5 149 3, .p2 3 2 263 17, .p3 10 11 43 23 2, .p2 3 5 71 3, .s 2, .p2 3 2 179 5, .p2 10 11 373 2, .s 2, .s 2, .p2 4 7 1493 2, .s 1, .p1 3 2 4481, .s 1,
  .p1 3 2 4483, .p2 4 3 59 2, .s 2, .p2 5 2 2243 23, .p2 15 2 641 7, .s 2, .p2 5 3 67 23, .s 2, .p2 5 2 499 3, .s 1, .p2 8 31 4493 2, .s 2, .s 2, .p2 3 5 281 2, .p2 5 2 1499 23, .p2 8 7 173 2, .p2 24 13 409 2, .p2 6 11 3 2]

def C18 : List Entry := [
  .p3 14 5 643 7 2, .p2 9 3 2251 3, .p2 4 5 79 2, .p2 3 11 563 2, .p3 3 3 53 17 3, .s 1, .p2 5 2 4507 23, .s 2, .s 2, .p3 7 3 41 23 2, .p2 11 2 347 13, .s 1, .p2 12 5 4513 2, .p2 3 2 61 37, .p2 3 2 43 7, .s 1, .p2 19 2 4517 7, .s 1, .s 2,
  .p2 3 11 113 2, .p2 3 3 137 3, .s 1, .s 2, .p2 6 5 3 2, .p2 48 11 241 2, .p3 24 37 73 31 2, .s 2, .p2 5 11 283 2, .p2 4 3 647 2, .p2 4 7 151 2, .p2 3 2 197 23, .s 2, .s 2, .p1 3 2 2267, .p2 3 2 907 3, .p2 3 2 7 3, .p2 6 5 349 2, .p1 3 2 2269,
  .p2 3 2 89 3, .s 2, .p2 3 2 239 19, .p2 6 5 757 3, .p2 3 2 59 7, .p2 5 11 71 2, .p2 6 2 101 3, .s 1, .p2 14 5 4547 2, .s 1, .p1 37 2 3961159, .s 2, .p2 4 5 41 2, .p2 7 3 569 2, .p2 17 2 2383 157, .s 2, .s 2, .p2 6 11 67 2, .p2 6 6 7 3,
  .p2 8 7 53 2, .p2 8 17 97 2, .s 1, .p1 3 2 4561, .p2 21 5 2281 2, .p2 24 17 3 2, .s 2, .p3 6 13 83 3 2, .s 1, .s 2, .p2 10 11 571 2, .p1 3 2 1523, .p2 6 11 457 2, .p2 5 2 653 7, .p2 12 13 127 2, .p2 3 2 269 17, .p1 3 2 2287, .p2 4 13 61 2,
  .p2 3 5 13 2, .s 2, .s 2, .s 2, .p2 12 17 229 2, .p2 43 2 186149 509, .s 1, .p2 10 2 4583 23, .s 2, .p2 5 2 131 7, .p2 4 3 2293 2, .p3 15 3 139 7 3, .p2 8 7 37 2, .p2 3 2 353 13, .s 1, .p2 10 2 4591 23, .p2 6 5 7 2, .s 2, .p2 6 5 2297 2, .s 2,
  .s 1, .p2 31 2 4597 503, .p2 4 3 11 2, .p2 6 2 73 3, .p3 3 11 23 5 2, .p2 4 3 107 2, .s 1, .p2 8 7 4603 2, .p2 11 2 1151 149, .p2 6 2 307 3, .p2 3 2 47 7, .s 2, .p1 3 5 2, .p2 6 5 419 2, .s 2, .p2 4 5 53 2, .p2 6 5 1153 2, .p3 14 11 659 7 2,
  .p2 3 2 769 3, .p3 3 2 71 13 3, .p2 3 5 577 2, .p2 5 3 23 3, .p1 3 2 2309, .p2 3 2 149 31, .s 1, .p2 6 11 4621 2, .p1 47 2 7998061, .p2 3 2 67 3, .s 2, .p2 4 3 5 2, .p2 8 13 257 2, .s 2, .p2 4 3 89 2, .p2 5 2 1543 23, .s 2, .p2 3 2 421 11,
  .p2 10 17 193 2, .p3 5 2 113 41 23, .s 2, .p2 4 7 103 2, .s 1, .p2 10 2 4637 23, .s 1, .s 2, .p2 3 19 29 2, .p3 4 5 23 17 2, .s 1, .p1 4 2 4643, .p2 6 5 3 2, .p2 3 2 929 3, .p2 6 29 101 2, .p2 14 5 1549 2, .s 1, .s 2, .s 1, .p2 6 13 4651 2,
  .p2 10 11 1163 2, .p3 10 2 47 23 3, .s 2, .s 2, .s 1, .p2 8 13 4657 2, .p3 18 2 137 61 3, .p2 5 2 1553 23, .p2 5 2 233 5, .p2 8 17 79 2, .s 1, .s 2, .p3 5 13 53 23 2, .p2 6 3 311 3, .p1 3 2 2333, .p3 10 11 359 23 2, .p2 5 2 389 23, .p2 3 2 29 7,
  .p2 18 2 467 3, .p2 3 2 173 3, .s 1, .s 2, .p3 15 2 41 7 3, .p3 3 2 17 11 5, .p3 54 22 359 3 2, .s 2, .s 1, .s 2, .p2 6 29 3 2, .p3 5 2 151 31 23, .p2 5 2 2341 23, .p2 3 2 223 7, .p1 3 2 1171, .p2 6 17 937 2, .p2 3 3 71 3, .p3 5 2 109 43 23,
  .p2 10 13 293 2, .p2 6 3 521 3, .s 1, .p1 3 2 4691, .p2 8 13 23 2, .p2 5 2 23 19, .s 2, .p2 3 2 313 3, .p2 3 5 587 2, .p2 8 29 11 2, .p2 4 5 3 2, .p2 3 2 127 37, .p2 6 11 47 2, .p1 3 2 1567, .s 1, .p2 24 13 4703 2, .p2 6 5 7 2, .s 2,
  .p2 6 19 181 2, .p2 32 7 523 2, .p2 12 5 107 2, .s 2, .s 2, .p2 5 2 673 7, .s 2, .p2 5 2 1571 23, .p1 37 2 3961159, .s 2, .p2 4 5 131 2, .s 2, .s 2, .p2 3 2 11 3, .s 1, .p2 14 5 4721 2, .s 1, .p2 12 5 4723 2, .p2 20 2 1181 23, .p2 3 11 7 3,
  .p2 3 2 139 17, .p2 24 13 163 2, .s 1, .s 2, .p2 4 3 43 2, .p2 16 5 241 2, .s 1, .p1 3 2 4733, .p2 3 2 263 3, .p2 18 2 947 3, .p2 3 5 37 2, .p2 6 2 1579 3, .p2 10 3 103 23, .p2 5 2 677 7, .s 2, .p2 3 2 431 11, .s 2, .p2 3 2 31 3, .p2 3 37 593 2,
  .p3 3 11 73 13 3, .p2 16 5 241 2, .p2 16 3 241 2, .p2 8 13 1187 2, .p2 5 2 1583 23, .s 1]

def C19 : List Entry := [
  .p2 6 13 4751 2, .p2 6 10 3 2, .s 2, .p2 5 2 2377 23, .p2 3 2 317 3, .p2 3 2 41 29, .p3 6 5 71 67 2, .s 1, .s 2, .p2 3 13 7 2, .p2 14 5 23 2, .p2 9 3 2381 3, .p2 5 3 433 23, .p2 6 5 397 2, .p2 10 2 953 5, .p2 4 3 2383 2, .p2 5 2 227 7,
  .p2 14 11 149 2, .p2 12 5 251 2, .p2 3 2 53 3, .p2 3 2 367 13, .p2 9 3 1193 3, .s 2, .s 2, .s 2, .p2 6 11 199 2, .s 2, .p2 8 7 2389 2, .p2 3 2 59 3, .p2 3 11 239 2, .p2 3 2 683 7, .s 1, .p2 7 2 4783 23, .p2 8 7 23 2, .p3 4 19 29 23 2, .s 1, .s 2,
  .s 1, .p2 6 5 4789 2, .p2 5 2 479 5, .p2 5 2 1597 23, .s 1, .p2 5 2 4793 23, .s 2, .p2 3 2 137 7, .p3 5 3 109 23 11, .p2 27 3 359 3, .s 1, .p2 5 2 4799 23, .s 1, .p1 3 2 4801, .s 2, .p2 5 2 1601 23, .p1 3 2 1201, .s 2, .p2 4 5 89 2,
  .p2 29 2 389111 11, .p2 4 3 601 2, .p2 5 2 229 7, .p3 3 3 37 13 3, .p2 3 2 283 17, .s 1, .s 2, .p2 3 2 83 29, .s 2, .s 1, .p2 8 7 4817 2, .p2 3 2 73 3, .s 2, .p2 3 11 241 2, .p2 6 3 1607 3, .p2 14 5 2411 2, .p2 3 2 53 7, .s 2, .p2 5 2 193 5,
  .p2 8 7 127 2, .s 2, .s 2, .p2 4 3 439 2, .s 1, .p2 10 2 4831 23, .p2 10 11 151 2, .p2 3 2 179 3, .p2 6 5 2417 2, .s 2, .p2 8 17 31 2, .s 2, .s 2, .p2 17 2 2383 1613, .p3 18 29 11 3 2, .p2 5 2 103 47, .p2 5 3 269 3, .p2 3 2 167 29, .s 2,
  .p3 4 7 23 19 2, .p1 3 2 2423, .s 2, .p3 5 13 101 23 2, .p2 6 5 373 2, .p3 9 2 97 61 3, .p2 4 5 7 2, .p2 7 3 1213 2, .p2 3 2 211 23, .p2 5 2 809 23, .p2 6 13 971 2, .p3 15 11 607 7 2, .p2 7 2 1619 23, .s 2, .p2 8 7 113 2, .s 1, .p1 3 2 4861, .s 2,
  .p2 4 5 1621 2, .p2 3 11 19 2, .p2 3 2 139 7, .p2 5 2 811 23, .p2 5 2 157 31, .s 2, .p2 8 7 541 2, .s 1, .p1 4 2 4871, .s 2, .s 2, .p2 4 3 2437 2, .p2 3 2 5 3, .s 1, .p1 5 2 4877, .p2 3 7 271 3, .p3 5 2 41 23 7, .p3 5 11 61 5 2, .p1 3 2 1627,
  .p2 5 2 2441 23, .s 2, .p3 3 13 37 3 2, .s 2, .p2 15 5 349 7, .p3 14 5 181 3 2, .s 1, .p2 11 2 4889 149, .s 2, .p3 6 29 73 67 2, .p2 10 11 1223 2, .p2 8 13 233 2, .p2 7 2 2447 23, .p3 5 2 89 23 5, .p2 6 11 3 2, .s 2, .p3 10 11 79 31 2, .s 2,
  .p2 30 11 7 2, .p2 48 5 241 2, .s 1, .s 2, .p2 10 11 613 2, .s 2, .p2 6 17 223 2, .p2 8 13 701 2, .s 1, .p1 5 2 4909, .s 2, .p2 5 3 1637 23, .s 2, .p2 8 13 17 2, .s 2, .p2 14 19 983 2, .p1 3 2 1229, .p3 10 2 149 23 3, .s 1, .s 2, .s 2,
  .p3 6 17 37 7 2, .p2 6 5 107 2, .p2 5 2 547 3, .p2 10 29 1231 2, .p2 12 11 197 2, .p2 5 2 821 23, .s 2, .s 2, .s 2, .s 1, .p1 5 2 4931, .s 1, .p2 54 3 4933 3, .p1 3 2 2467, .p3 6 5 47 7 3, .s 1, .p2 6 5 4937 2, .p2 7 2 823 23, .p2 3 2 449 11,
  .p3 6 11 19 3 2, .p2 8 13 3 2, .s 1, .s 2, .p2 20 11 23 2, .s 2, .p2 4 3 2473 2, .p2 16 5 241 2, .p2 14 17 1237 2, .p2 10 2 101 7, .s 1, .p2 6 11 4951 2, .p2 6 5 619 2, .s 2, .s 2, .p2 14 11 991 2, .s 1, .p1 5 2 4957, .p2 4 3 67 2, .p2 3 2 29 3,
  .p2 3 22 31 2, .p2 3 2 41 11, .s 2, .p2 3 2 709 7, .p2 3 2 73 17, .p2 12 17 331 2, .s 1, .p1 5 2 4967, .s 1, .p2 10 2 4969 23, .p2 8 19 71 2, .p2 8 7 1657 2, .s 1, .p2 14 17 4973 2, .p2 4 11 829 2, .p2 3 2 199 5, .p2 3 5 311 2, .p2 8 13 79 2,
  .p2 16 3 241 2, .p2 6 5 383 2, .p2 12 11 83 2, .p2 13 2 1423 293, .s 2, .p3 5 2 151 23 11, .s 2, .p2 6 11 997 2, .s 1, .s 2, .p2 24 13 43 2, .s 2, .p2 6 13 499 2, .p3 30 2 23 7 3, .s 1, .p2 24 13 4993 2, .p2 5 2 227 23, .s 2, .p1 3 2 1249, .s 2,
  .s 1, .p1 3 2 4999, .p2 5 2 23 5]

def C20 : List Entry := [
  .p2 5 2 1667 23, .s 1, .p1 3 2 5003, .s 2, .s 2, .p2 4 3 2503 2, .p2 6 2 1669 3, .s 1, .p1 3 2 5009, .s 1, .p2 23 2 5011 1259, .p2 6 5 179 2, .p2 7 2 557 23, .p2 11 2 149 23, .p3 14 11 59 23 2, .p3 3 10 19 3 2, .p2 12 19 173 2, .p2 3 2 193 13,
  .p2 4 17 239 2, .s 1, .p1 4 2 5021, .s 1, .p2 7 2 5023 23, .s 2, .p2 3 2 67 3, .p2 9 2 359 3, .p2 6 5 457 2, .p2 10 19 419 2, .p1 37 2 3961159, .s 2, .p2 4 10 43 2, .p2 8 13 37 2, .p2 17 2 2383 719, .s 2, .p2 8 17 53 2, .p2 9 2 1259 3, .s 2, .s 1,
  .s 2, .p3 7 31 23 7 2, .p1 3 2 71, .p2 8 13 2521 2, .p2 15 2 41 3, .p2 3 11 97 2, .s 2, .p2 6 2 29 3, .p2 8 13 103 2, .p2 14 11 631 2, .p2 6 5 3 2, .s 1, .p1 5 2 5051, .p2 6 5 421 2, .p2 5 2 163 31, .p2 3 2 19 7, .s 2, .p2 3 5 79 2, .s 2, .s 1,
  .p2 7 2 5059 23, .s 2, .p3 30 2 241 7 3, .p2 21 5 2531 2, .p2 3 2 83 61, .p2 3 11 211 2, .p3 15 3 1013 7 3, .p2 11 2 149 23, .s 2, .s 2, .p2 4 3 137 2, .p2 4 7 13 2, .p2 6 19 461 2, .p2 12 13 317 2, .p2 3 2 89 3, .p3 12 5 59 43 2, .p2 5 2 7 5,
  .s 1, .p2 45 2 5077 23, .p1 3 2 2539, .p2 4 11 1693 2, .s 1, .p1 4 2 5081, .p2 16 5 241 2, .s 2, .p2 4 3 41 2, .s 2, .s 1, .p2 15 3 5087 7, .p2 10 11 53 2, .p2 6 2 727 7, .p2 3 5 509 3, .p1 3 2 1697, .s 2, .p2 3 2 463 11, .p2 27 2 359 3,
  .p2 3 5 1019 3, .p2 4 5 7 2, .p2 5 2 1699 23, .s 1, .p2 10 2 5099 23, .s 1, .p2 27 3 5101 3, .s 2, .p2 7 2 7 3, .s 2, .p2 10 2 1021 5, .s 1, .p2 12 11 5107 2, .p1 3 2 1277, .p2 3 3 131 3, .p2 13 2 1423 73, .p2 3 2 269 19, .s 1, .p2 12 5 5113 2,
  .p2 10 11 2557 2, .s 2, .p2 10 13 1279 2, .p3 6 5 43 7 2, .s 1, .p2 20 2 5119 23, .p1 6 11 2, .p2 24 37 569 2, .s 2, .s 2, .p2 3 2 61 7, .s 2, .p2 8 19 233 2, .s 2, .p2 3 5 641 2, .p2 3 2 223 23, .s 2, .p2 5 2 733 7, .s 2, .p2 27 2 359 3, .s 2,
  .p2 4 3 79 2, .p2 3 5 107 2, .s 2, .p2 8 13 367 2, .p2 12 5 571 2, .p2 5 11 257 5, .p2 3 2 97 53, .p1 37 2 3961159, .s 2, .s 2, .p2 5 2 7 5, .s 1, .p2 19 2 5147 7, .s 2, .p2 6 5 271 2, .s 2, .p2 3 3 101 3, .s 1, .p2 8 7 5153 2, .p2 3 2 859 3,
  .p2 3 2 1031 3, .p2 11 2 1289 149, .p2 5 2 191 3, .p1 3 2 2579, .s 2, .p2 12 17 43 2, .p2 3 2 397 13, .p2 32 7 29 2, .p1 3 2 1721, .p1 37 2 3961159, .p2 3 2 1033 3, .s 1, .p2 6 5 5167 2, .p2 4 3 23 2, .p2 12 5 1723 2, .s 1, .p1 4 2 5171,
  .p2 7 17 431 2, .s 2, .p2 6 5 199 2, .p2 4 7 23 2, .p2 14 5 647 2, .s 2, .s 1, .s 2, .p3 18 2 61 37 3, .p2 13 2 1423 157, .p2 8 17 2591 2, .p2 5 2 73 71, .p1 4 11 2, .p3 10 2 61 23 5, .p1 3 2 2593, .s 2, .s 1, .p2 6 5 5189 2, .s 2, .p2 8 7 179 2,
  .p3 15 13 59 7 2, .s 2, .p2 6 10 7 2, .p2 5 2 1039 5, .s 1, .p2 21 2 5197 7, .s 2, .s 2, .p2 12 11 5 2, .p2 6 2 743 7, .p2 6 2 17 3, .p3 12 5 43 11 2, .s 2, .p2 8 7 347 2, .p2 6 11 137 2, .p2 17 2 2383 127, .s 1, .s 2, .p2 3 2 521 3, .p2 6 3 193 3,
  .p2 5 2 1303 23, .s 2, .p2 3 2 79 3, .p3 14 17 149 7 2, .p2 3 5 163 2, .p3 15 2 47 7 3, .p2 7 2 2609 23, .p2 4 3 307 2, .p2 3 2 29 3, .p2 5 2 227 23, .s 2, .s 2, .p2 7 3 653 2, .p3 6 13 5 3 2, .s 1, .p2 16 3 5227 2, .p2 4 3 1307 2, .s 2, .s 1,
  .p1 5 2 5231, .s 1, .p2 10 2 5233 23, .s 2, .s 2, .s 1, .p2 12 17 5237 2, .p2 8 13 97 2, .s 2, .p2 4 3 131 2, .p2 6 2 1747 3, .p2 5 2 2621 23, .p3 14 17 107 7 2, .p2 8 7 23 2, .p2 10 5 1049 5, .p2 8 7 61 2, .s 2, .p2 12 5 41 2, .p2 3 2 181 29,
  .s 2]

def C21 : List Entry := [
  .p2 3 2 89 59, .p3 5 3 101 23 13, .p2 8 7 103 2, .s 2, .p2 3 3 1051 3, .p2 3 3 73 3, .p2 7 2 751 7, .p2 3 2 239 11, .p2 4 7 1753 2, .s 1, .p1 3 2 5261, .p2 56 17 877 2, .p2 3 2 277 19, .s 2, .p2 3 2 13 3, .p2 5 2 2633 23, .p2 14 2 229 23, .s 2,
  .s 2, .s 2, .p2 5 2 251 7, .s 1, .p1 3 2 5273, .p3 15 5 293 7 3, .s 2, .p2 48 5 1319 2, .p2 6 2 1759 3, .s 1, .p1 3 2 5279, .s 1, .p1 5 2 5281, .p3 15 3 139 7 3, .p2 5 7 587 3, .p3 44 5 1321 23 2, .p2 3 2 151 7, .p2 8 7 881 2, .p2 8 19 311 2, .s 2,
  .p3 10 2 43 41 3, .s 2, .p3 4 3 37 23 2, .p2 6 3 7 3, .s 2, .p2 4 3 2647 2, .s 2, .s 1, .p2 27 2 5297 3, .p2 4 5 883 2, .p2 3 2 757 7, .p2 8 14 5 2, .p2 3 11 31 3, .s 1, .p2 12 5 5303 2, .s 2, .s 2, .p2 4 3 379 2, .p2 13 2 1423 29, .s 1,
  .p1 5 2 5309, .p2 4 11 59 2, .p2 5 2 113 47, .p2 14 5 83 2, .p2 3 3 7 3, .p2 7 2 2657 23, .p2 3 2 1063 3, .p2 9 2 443 3, .s 2, .p2 20 2 2659 23, .s 2, .s 2, .p2 5 2 313 23, .s 1, .p2 10 2 5323 23, .p2 6 10 11 2, .p2 16 11 241 2, .p1 3 2 2663, .s 2,
  .s 2, .p1 3 2 73, .s 2, .p1 3 2 1777, .s 1, .p1 3 2 5333, .p2 3 2 127 7, .p3 6 19 97 3 2, .p2 6 11 29 2, .p2 5 2 593 3, .s 2, .p2 6 5 281 2, .p2 6 11 89 2, .p2 3 2 109 7, .p2 5 2 2671 23, .p2 3 2 137 3, .s 2, .p2 14 11 1069 2, .s 1,
  .p2 20 2 5347 23, .p2 5 2 191 7, .s 2, .s 1, .p1 5 2 5351, .s 2, .s 2, .p2 4 3 2677 2, .s 2, .p2 3 5 103 2, .p2 12 19 487 2, .p3 14 17 47 23 2, .p2 3 2 233 23, .p3 10 11 67 5 2, .p2 15 2 1787 3, .p2 5 2 383 7, .p3 45 2 173 23 3, .p2 4 7 149 2,
  .s 2, .p2 4 3 2683 2, .p2 7 2 1789 23, .s 2, .s 2, .p2 3 2 179 3, .p3 14 5 131 41 2, .p2 6 5 79 2, .p1 37 2 3961159, .p2 11 2 2687 149, .s 2, .p1 4 5 2, .s 2, .p2 4 3 2689 2, .s 2, .s 1, .p1 4 2 5381, .s 2, .s 2, .p2 5 2 673 23, .p2 3 2 359 3,
  .s 1, .s 2, .s 2, .p2 3 2 317 17, .s 2, .p2 4 5 599 2, .s 1, .p2 8 7 5393 2, .s 2, .p3 20 11 83 23 2, .p3 36 7 23 3 2, .s 2, .s 1, .p2 12 5 5399 2, .p2 6 29 3 2, .p2 3 2 491 11, .p3 9 2 73 61 3, .p2 4 5 1801 2, .p2 3 2 193 7, .p2 5 2 47 23, .s 1,
  .s 2, .s 2, .p2 3 5 601 3, .s 2, .p2 15 2 773 7, .s 1, .p1 5 2 5413, .s 2, .p2 3 2 19 3, .s 1, .p1 5 2 5417, .s 1, .s 2, .p2 6 11 271 2, .p2 3 2 139 3, .p2 8 7 2711 2, .p3 3 2 29 17 11, .p2 4 7 113 2, .s 2, .p2 9 2 2713 3, .p2 5 2 67 3,
  .p2 3 2 59 23, .p2 8 7 89 2, .s 1, .p2 10 2 5431 23, .s 2, .p2 4 5 1811 2, .p2 8 17 11 2, .p2 32 7 1087 2, .s 1, .s 2, .s 2, .p2 4 11 7 2, .s 1, .p1 5 2 5441, .s 1, .s 2, .s 2, .s 2, .p2 5 2 389 7, .s 2, .s 1, .p2 32 5 5449 2, .p2 5 2 109 5,
  .p2 10 2 79 23, .p3 7 3 47 29 2, .s 2, .p2 4 7 101 2, .p2 6 19 1091 2, .p3 5 19 31 23 2, .s 2, .p1 3 2 2729, .p2 3 2 103 53, .s 2, .p2 3 2 127 43, .p2 5 2 2731 23, .s 2, .p2 3 13 683 2, .p2 6 17 1093 2, .p2 4 5 911 2, .p2 8 17 11 2, .p2 4 3 1367 2,
  .p1 3 2 1823, .s 1, .p1 4 2 5471, .p2 6 10 3 2, .p2 12 5 421 2, .p3 3 2 23 17 7, .p3 15 2 73 5 3, .s 1, .s 2, .s 1, .s 2, .p2 4 3 137 2, .p2 3 2 7 3, .s 1, .p2 19 2 5483 7, .s 2, .s 2, .p2 6 11 211 2, .p2 8 13 59 2, .s 2, .p2 8 7 499 2,
  .p2 9 7 61 3, .p2 26 2 1423 17, .p2 24 17 1373 2, .p1 3 2 1831, .p2 64 3 1471 2, .p2 3 2 157 7, .p2 3 5 229 2, .p2 8 13 239 2, .p2 5 2 2749 23, .p2 3 3 47 3, .s 1]

def C22 : List Entry := [
  .p2 6 11 5501 2, .s 1, .p1 3 2 5503, .p2 5 19 43 2, .p2 3 7 367 3, .s 1, .s 2, .p2 5 3 23 3, .p2 3 3 787 7, .s 2, .p2 3 3 167 3, .p2 8 7 53 2, .s 2, .p2 4 11 919 2, .s 2, .p2 8 17 197 2, .s 2, .s 1, .p1 3 2 5519, .s 1, .p2 18 3 5521 3, .s 2,
  .p2 7 2 263 7, .p2 7 3 1381 2, .p3 11 2 149 13 5, .s 1, .p2 15 2 5527 7, .p3 33 5 691 149 2, .s 2, .s 1, .p2 14 5 5531 2, .p2 7 11 461 2, .p2 7 2 503 23, .s 2, .p2 3 2 41 3, .p2 3 5 173 2, .p2 24 19 7 2, .p2 3 2 71 3, .p2 3 2 191 29, .s 2,
  .p2 10 2 1847 3, .p3 10 11 163 23 2, .s 2, .p2 4 13 23 2, .p2 6 11 1109 2, .p2 4 3 59 2, .p2 6 3 43 3, .s 2, .p2 3 2 179 31, .s 2, .p2 13 2 1423 61, .p2 5 13 347 2, .p2 3 2 617 3, .p1 3 2 2777, .s 2, .s 1, .p1 5 2 5557, .p2 4 3 397 2, .s 2,
  .p2 6 11 139 2, .p2 5 2 83 67, .s 1, .p2 15 2 5563 7, .p2 3 17 107 2, .p3 7 2 53 23 7, .p2 16 3 241 2, .p2 17 2 2383 293, .s 1, .s 2, .p2 3 3 557 3, .p2 3 2 619 3, .s 1, .p1 3 2 5573, .p2 3 2 929 3, .s 2, .p2 3 5 41 2, .p3 10 2 23 13 3, .s 2,
  .p2 6 2 797 7, .s 1, .p2 8 29 5581 2, .p2 5 2 2791 23, .s 2, .p2 9 11 349 3, .p2 5 2 1117 5, .p2 6 2 7 3, .s 2, .p2 3 5 127 2, .p2 10 2 23 3, .s 1, .p1 5 2 5591, .p2 16 5 241 2, .p3 14 11 47 7 2, .s 2, .p2 6 3 373 3, .p2 8 7 1399 2, .p2 6 5 193 2,
  .s 2, .p2 6 5 509 2, .s 2, .p2 8 7 1867 2, .p2 6 5 2801 2, .p2 5 2 431 23, .p2 4 11 467 2, .p3 3 2 59 19 3, .p1 3 2 2803, .p2 8 17 89 2, .s 2, .p2 4 2 79 71, .p3 6 19 17 3 2, .p3 14 5 181 31 2, .p2 17 2 2383 23, .p2 7 2 1871 23, .p2 15 2 401 7,
  .p2 5 2 1123 5, .p2 26 5 1423 2, .p2 16 3 241 2, .p2 10 11 53 2, .s 2, .p2 14 11 281 2, .p2 4 3 73 2, .s 1, .p1 3 2 5623, .p2 8 7 37 2, .p2 6 3 5 3, .p2 6 11 97 2, .s 2, .p2 3 3 67 7, .p2 8 7 433 2, .p2 4 3 563 2, .p2 10 2 1877 3, .p1 6 5 2, .s 2,
  .p2 5 2 313 3, .s 2, .p2 4 3 1409 2, .p2 14 5 1879 2, .s 1, .p2 12 5 5639 2, .s 1, .p1 5 2 5641, .s 2, .s 2, .p2 12 5 83 2, .p2 3 2 1129 3, .s 1, .p2 20 2 5647 23, .p2 3 5 353 2, .p2 5 2 269 7, .s 1, .p1 5 2 5651, .s 1, .p1 3 2 5653, .s 2, .s 2,
  .s 1, .p2 12 11 5657 2, .s 1, .p1 5 2 5659, .s 2, .p3 14 5 37 3 2, .p2 8 23 149 2, .s 2, .s 2, .p2 13 2 1423 103, .p2 18 3 2833 3, .p2 12 29 1889 2, .s 1, .s 2, .p2 4 13 3 2, .p2 3 2 107 53, .p2 9 2 709 3, .p2 16 7 241 2, .s 2, .p2 6 19 227 2,
  .p2 4 5 43 2, .p2 5 2 811 7, .s 2, .p2 4 7 631 2, .p2 3 11 71 2, .p2 5 2 23 19, .s 1, .s 2, .s 2, .p2 3 2 379 3, .p2 6 17 2843 2, .p3 20 17 23 11 2, .s 1, .s 2, .p2 6 11 569 2, .p2 3 2 271 7, .s 1, .p1 3 2 5693, .s 2, .p3 3 2 67 17 3,
  .p2 10 11 89 2, .p2 10 2 211 3, .s 2, .s 2, .s 1, .p2 30 2 5701 3, .s 2, .p2 18 2 1901 3, .s 2, .p2 4 3 163 2, .p2 3 2 317 3, .p2 6 5 439 2, .s 2, .p3 10 5 173 23 3, .s 1, .p1 5 2 5711, .s 2, .p2 16 3 241 2, .p2 4 3 2857 2, .p1 37 2 3961159, .s 1,
  .s 2, .p2 8 13 953 2, .p2 3 2 43 7, .p2 6 17 3 2, .p2 8 13 1907 2, .p2 10 17 2861 2, .s 2, .p3 5 2 53 23 3, .p3 14 17 229 5 2, .p2 9 3 409 3, .p2 6 3 83 3, .p2 10 11 179 2, .p2 3 2 337 17, .p2 3 5 191 3, .p2 3 3 521 11, .p2 6 5 1433 2, .s 2,
  .p3 21 10 61 7 2, .p3 6 13 37 31 2, .s 1, .p2 7 2 5737 23, .s 2, .s 2, .s 1, .p2 10 2 5741 23, .s 1, .p1 5 2 5743, .p2 4 3 359 2, .p2 4 11 383 2, .p2 6 23 13 2, .p2 5 2 821 7, .s 1, .p2 6 5 5749 2, .p2 3 3 23 5]

def C23 : List Entry := [
  .p2 30 7 71 3, .p2 14 5 719 2, .p2 5 2 523 23, .p2 4 11 137 2, .p2 6 11 1151 2, .p1 3 2 1439, .p2 6 2 101 3, .p2 5 2 2879 23, .p3 15 2 443 7 3, .s 2, .p2 16 3 823 2, .s 2, .p2 3 2 113 3, .s 2, .p2 4 3 1153 2, .p2 3 2 31 3, .p2 5 2 79 73, .s 2,
  .p2 4 7 641 2, .p2 3 2 577 3, .p2 6 13 199 2, .p3 10 11 37 3 2, .p2 7 2 251 23, .s 2, .p2 3 2 7 3, .p2 9 2 19 3, .p2 5 2 109 53, .s 1, .p2 12 5 5779 2, .p2 3 11 17 2, .p2 13 2 1423 47, .s 1, .s 2, .p2 4 7 241 2, .s 2, .p2 6 17 263 2, .s 2,
  .p2 7 3 1447 2, .s 2, .s 1, .p2 24 19 5791 2, .p2 12 11 181 2, .s 2, .p1 3 2 2897, .p2 4 3 61 2, .p2 3 3 7 3, .p3 5 2 31 23 17, .p2 4 3 223 2, .s 2, .s 1, .p1 3 2 5801, .p3 15 3 967 7 3, .s 2, .s 2, .p2 3 2 43 3, .s 1, .s 2, .s 2, .p1 37 2 3961159,
  .p3 12 31 83 7 2, .p2 3 3 149 3, .s 1, .p1 5 2 5813, .s 2, .p2 5 2 1163 5, .p2 9 2 727 3, .s 2, .p1 3 2 2909, .p2 3 2 23 11, .s 1, .p1 3 2 5821, .s 2, .s 2, .p2 5 11 7 2, .s 2, .s 1, .p2 7 2 5827 23, .p2 3 2 47 31, .p2 4 19 67 2, .s 2, .p2 4 3 7 2,
  .s 2, .p2 32 5 307 2, .p2 6 5 2917 2, .p2 6 2 389 3, .p2 10 11 1459 2, .p2 8 23 449 2, .s 1, .p2 7 2 5839 23, .p2 3 11 73 2, .p3 14 5 59 3 2, .s 1, .p1 4 2 5843, .p2 3 2 487 3, .s 2, .p2 3 2 79 37, .p2 7 2 1949 23, .s 1, .p1 3 2 5849, .s 1,
  .p2 8 13 5851 2, .s 2, .s 2, .p2 15 2 2927 7, .s 2, .s 1, .p2 24 19 5857 2, .s 2, .s 2, .s 1, .p1 3 2 5861, .s 2, .p3 3 2 41 13 11, .p2 9 3 733 3, .s 2, .s 1, .p2 12 29 5867 2, .s 1, .p2 11 2 5869 149, .p2 24 23 587 2, .p3 5 2 103 23 19, .s 2,
  .p2 3 2 839 7, .s 2, .p2 5 2 47 5, .p3 5 3 113 23 13, .p2 5 2 653 3, .s 1, .p1 4 2 5879, .s 1, .p2 8 7 5881 2, .p2 8 13 173 2, .p1 37 2 3961159, .p2 8 7 1471 2, .s 2, .p2 4 5 109 2, .p2 7 2 29 7, .p1 4 3 2, .p2 4 7 151 2, .p3 3 2 31 19 3,
  .p2 5 2 137 43, .p2 6 5 491 2, .p2 3 2 83 71, .p2 6 5 421 2, .s 2, .s 1, .s 2, .p2 3 2 983 3, .p2 6 5 347 2, .s 2, .p2 3 2 281 7, .s 1, .p1 3 2 5903, .s 2, .p2 6 17 1181 2, .p2 10 11 2953 2, .s 2, .s 2, .p2 3 2 311 19, .p2 3 2 197 3,
  .p2 16 3 257 2, .p2 56 17 739 2, .p2 10 2 73 3, .s 2, .s 2, .p3 3 3 29 17 3, .p2 13 2 1423 97, .p2 5 2 269 23, .s 2, .p1 16 3 2, .p2 6 11 191 2, .s 1, .p1 3 2 5923, .p2 12 5 1481 2, .p2 3 2 79 3, .s 1, .p1 5 2 5927, .p2 4 5 23 2, .s 2,
  .p2 28 3 593 2, .p2 3 2 659 3, .s 2, .p2 5 2 349 23, .p3 3 2 43 23 3, .p2 12 11 1187 2, .p2 6 17 53 2, .p2 6 2 1979 3, .s 1, .s 2, .p2 4 13 3 2, .p2 20 2 457 23, .s 2, .p2 4 5 283 2, .s 2, .p3 3 2 41 29 3, .p2 27 3 991 3, .p3 14 5 313 23 2,
  .p2 10 11 1487 2, .p2 3 2 661 3, .p2 13 2 1423 7, .p2 6 13 541 2, .s 1, .s 2, .s 2, .p2 6 5 397 3, .p2 5 3 1489 23, .s 2, .s 2, .p2 5 2 101 59, .p2 3 13 149 2, .p2 16 5 1987 2, .p2 5 2 271 23, .s 2, .s 2, .p2 3 11 1193 3, .p2 4 3 157 2,
  .p2 6 5 3 2, .p2 3 5 373 2, .s 2, .s 2, .p2 3 3 853 7, .s 2, .p3 5 2 181 23 11, .p2 6 5 103 2, .s 2, .p2 3 2 83 3, .p3 6 5 139 43 2, .p2 3 2 61 7, .p2 5 2 1993 23, .s 1, .p2 23 2 5981 1259, .s 2, .s 2, .s 2, .p2 6 2 7 3, .s 1, .p1 5 2 5987,
  .p2 3 2 499 3, .p2 3 3 113 53, .p2 9 2 599 3, .p1 3 2 1997, .p2 16 3 241 2, .s 2, .p2 3 2 37 3, .s 2, .p2 6 11 1499 2, .p2 5 2 1999 23, .s 2, .s 2, .p2 4 11 5 2]

def C24 : List Entry := [
  .p2 3 2 353 17, .p2 5 2 3001 23, .s 2, .p2 12 5 79 2, .p2 4 3 1201 2, .s 1, .s 2, .p3 15 13 751 7 2, .p2 10 3 2003 3, .s 1, .p1 4 2 6011, .s 2, .p2 5 2 859 7, .p2 12 5 97 2, .p2 4 7 401 2, .p2 18 5 3 2, .s 2, .p1 49 2 11543981, .p3 10 29 463 23 2,
  .s 2, .p2 5 2 223 3, .p2 20 2 3011 23, .p2 8 7 317 2, .s 2, .p2 5 2 241 5, .p2 3 2 131 23, .p2 7 2 41 7, .s 1, .p1 4 2 6029, .p2 3 3 67 3, .p2 5 2 163 37, .p3 30 19 7 3 2, .p2 4 5 2011 2, .s 2, .p3 3 3 71 17 3, .s 1, .s 2, .p2 56 17 3019 2,
  .p2 6 2 61 3, .s 2, .p2 21 2 863 7, .s 1, .p1 3 2 6043, .p1 3 2 1511, .p3 7 2 31 23 13, .s 1, .p2 6 5 6047 2, .p2 3 5 3 2, .s 2, .p3 9 2 61 11 3, .p2 6 2 2017 3, .s 1, .p1 3 2 6053, .p2 3 3 1009 3, .p1 37 2 3961159, .p2 14 5 757 2, .p2 6 3 673 3,
  .p2 8 7 233 2, .s 2, .s 2, .p2 16 3 241 2, .p2 9 2 433 3, .s 2, .p2 9 3 379 3, .p2 12 13 1213 2, .s 1, .p1 5 2 6067, .s 2, .p2 3 2 17 7, .s 2, .p2 3 2 467 13, .s 1, .s 2, .s 2, .p3 7 3 23 5 3, .p2 5 2 31 7, .p3 30 11 103 3 2, .s 1, .s 2,
  .p2 3 13 19 2, .p1 3 2 2027, .s 2, .p2 3 2 79 7, .p2 9 2 13 3, .p2 5 2 1217 5, .p2 3 3 179 17, .p2 6 2 2029 3, .s 1, .p1 5 2 6089, .s 1, .p1 5 2 6091, .p2 6 5 1523 2, .p2 15 3 677 3, .p2 3 2 277 11, .p2 11 2 149 23, .p2 10 13 127 2,
  .p3 5 5 67 23 7, .p1 4 2 3049, .p2 13 2 1423 107, .s 1, .p1 5 2 6101, .s 2, .p2 24 29 359 2, .p2 6 5 109 2, .s 2, .p2 13 2 1423 71, .p2 5 2 197 31, .p2 3 2 509 3, .s 2, .p2 4 3 47 2, .p2 3 2 97 3, .s 1, .p1 3 2 6113, .p2 11 2 1019 149,
  .p2 10 2 1223 5, .p2 20 17 23 2, .p3 21 5 2039 7 2, .s 2, .s 2, .s 1, .p2 15 2 6121 7, .p2 5 2 3061 23, .s 2, .s 2, .p2 3 2 7 5, .p2 6 2 1021 3, .p2 5 2 557 23, .s 2, .s 2, .s 1, .p1 5 2 6131, .s 1, .p2 8 7 6133 2, .p1 3 2 3067, .p2 5 3 409 5,
  .p2 3 5 59 2, .s 2, .p2 16 7 241 2, .p2 7 2 877 7, .p3 9 2 307 61 3, .p2 8 13 89 2, .s 1, .p2 15 2 6143 7, .s 2, .s 2, .p2 3 2 439 7, .p2 8 7 683 2, .p2 12 5 53 2, .p3 6 5 43 3 2, .s 1, .p1 3 2 6151, .p2 9 2 769 3, .s 2, .p2 8 7 181 2,
  .p2 14 17 1231 2, .p2 6 17 3 2, .s 2, .s 2, .p2 10 2 2053 3, .p2 6 13 7 2, .p2 4 3 101 2, .s 1, .p2 12 5 6163 2, .s 2, .p2 4 11 137 2, .p2 14 5 3083 2, .p2 5 2 881 7, .p2 7 5 257 2, .p2 3 3 199 31, .p2 3 2 617 3, .p2 6 2 11 3, .s 1, .s 2,
  .p2 6 10 7 3, .s 2, .p2 5 11 193 2, .s 2, .p2 5 2 3089 23, .p2 3 2 167 37, .p2 12 11 103 2, .p2 3 2 883 7, .p2 6 5 281 2, .p2 4 5 229 2, .p2 8 7 773 2, .p2 4 3 1237 2, .p2 3 3 1031 3, .p2 6 5 269 2, .s 2, .s 2, .p3 10 11 619 5 2, .p2 3 2 151 41,
  .s 2, .s 2, .p2 4 3 163 2, .p3 6 3 59 7 3, .s 1, .p1 5 2 6197, .s 1, .p2 8 7 6199 2, .p2 4 3 31 2, .p2 3 2 53 3, .s 1, .s 2, .p2 3 2 47 3, .s 2, .p2 4 3 107 2, .p2 5 2 2069 23, .p2 3 5 97 2, .p2 4 3 887 2, .s 1, .p2 18 3 6211 3, .p2 9 3 1553 3,
  .s 2, .p2 3 2 239 13, .s 2, .s 1, .p1 5 2 6217, .p1 3 2 3109, .s 2, .s 1, .p1 3 2 6221, .p3 6 5 61 3 2, .p2 5 2 127 7, .s 2, .p3 7 3 83 23 5, .p3 10 13 283 23 2, .p3 10 17 479 23 2, .s 1, .s 2, .s 2, .p2 13 2 1423 67, .p3 9 7 61 41 3,
  .p2 10 2 271 23, .p2 7 2 1039 23, .p3 3 2 43 29 3, .p2 6 13 1559 2, .s 2, .s 2, .p2 6 5 367 2, .p2 6 11 3 2, .p2 18 2 79 3, .p2 6 5 3121 2, .p1 3 2 2081, .p3 21 5 223 7 2, .p2 5 2 1249 5, .s 1, .p2 14 5 6247 2, .s 2, .p2 5 2 2083 23, .s 2]

def C25 : List Entry := [
  .p2 3 3 47 7, .p2 10 13 521 2, .p2 3 2 37 13, .s 2, .p3 10 2 139 5 3, .s 1, .s 2, .s 2, .s 2, .p2 6 11 313 2, .p2 6 3 2087 3, .s 1, .p1 3 2 6263, .p2 8 13 3 2, .p3 7 2 179 23 7, .p2 8 7 241 2, .p2 6 2 2089 3, .s 1, .p1 4 2 6269, .s 1, .p1 5 2 6271,
  .p2 15 17 7 2, .p2 3 2 41 3, .p2 6 5 3137 2, .p2 6 11 251 2, .s 1, .s 2, .p3 10 11 73 43 2, .s 2, .s 2, .p2 3 2 571 11, .s 2, .p2 32 5 103 2, .p2 12 5 1571 2, .p2 5 2 419 5, .s 1, .s 2, .p2 3 5 131 2, .p2 3 2 331 19, .s 2, .p2 6 3 233 3, .s 2,
  .p3 4 3 31 29 2, .s 2, .p2 6 11 1259 2, .p2 8 7 787 2, .p2 16 5 2099 2, .s 1, .p1 3 2 6299, .s 1, .p2 14 5 6301 2, .p2 9 2 137 23, .s 2, .p2 5 11 197 2, .p2 3 2 97 13, .p2 5 2 1051 23, .p3 6 5 53 7 2, .p2 48 5 241 2, .p2 7 2 701 23, .s 1,
  .p1 3 2 6311, .p2 7 11 263 2, .p3 14 11 107 59 2, .s 2, .s 2, .s 1, .s 2, .p2 11 2 13 3, .p1 37 2 3961159, .s 2, .p2 8 17 7 2, .s 1, .p1 5 2 6323, .p3 10 29 31 3 2, .p3 6 17 5 3 2, .p2 5 2 3163 23, .s 2, .s 1, .s 2, .p2 4 7 211 2, .p2 14 2 487 13,
  .s 2, .p2 7 2 2111 23, .s 2, .s 2, .s 1, .p2 27 2 6337 3, .p2 8 7 3169 2, .p2 4 11 2113 2, .p2 5 2 317 5, .p3 30 11 373 3 2, .s 1, .p1 5 2 6343, .p2 3 19 61 2, .p2 3 2 47 3, .p2 6 13 167 2, .p3 15 2 577 7 3, .p1 5 2 23, .s 2, .p2 3 2 127 5,
  .p3 10 2 73 29 3, .s 1, .p1 3 2 6353, .p2 3 2 353 3, .p3 6 11 41 31 2, .p2 4 3 227 2, .p2 6 3 163 3, .s 1, .s 2, .s 1, .p1 5 2 6361, .p2 6 5 3181 2, .p2 27 5 359 3, .p2 13 2 1423 43, .p2 8 29 67 2, .s 1, .s 2, .s 2, .s 2, .p2 16 3 241 2,
  .p2 5 2 277 23, .s 1, .s 2, .p1 3 2 3187, .s 2, .p2 3 5 797 2, .p2 5 2 911 7, .s 1, .p1 3 2 6379, .p3 6 13 29 3 2, .p2 4 5 709 2, .p2 7 2 3191 23, .p2 12 5 491 2, .p2 3 11 7 2, .p1 3 2 1277, .p2 8 13 103 2, .p2 12 19 2129 2, .s 1, .s 2,
  .p2 4 7 71 2, .p2 3 3 83 7, .s 2, .p2 4 5 2131 2, .s 2, .p2 5 2 1279 5, .s 1, .s 2, .p2 14 11 457 2, .p2 6 2 79 3, .p1 8 17 2, .p2 6 2 173 37, .s 2, .p2 5 2 337 23, .p1 3 2 1601, .p3 5 2 61 7 5, .p2 24 13 3203 2, .p2 6 2 149 43, .p2 3 2 89 3, .s 2,
  .s 2, .p2 4 5 2137 2, .s 2, .s 2, .p2 5 2 1069 23, .p2 6 11 1283 2, .p2 3 5 401 2, .p2 7 2 31 23, .p2 42 5 3209 2, .s 2, .s 1, .p1 3 2 6421, .p2 12 11 13 2, .s 2, .p2 3 13 73 2, .p1 47 2 7998061, .s 1, .p2 10 2 6427 23, .p1 3 2 1607,
  .p2 5 2 2143 23, .s 2, .p2 3 2 109 59, .s 2, .p2 10 2 919 7, .s 2, .p3 3 3 13 11 3, .p2 6 11 1609 2, .p2 5 2 157 41, .p2 4 5 37 2, .p3 30 43 137 3 2, .p2 4 6 23 2, .p3 10 2 113 23 3, .p2 6 5 3221 2, .p2 8 7 379 2, .p2 12 5 179 2, .s 2,
  .p2 4 3 293 2, .p2 7 2 307 7, .s 1, .p1 4 2 6449, .s 1, .p2 8 7 6451 2, .s 2, .s 2, .s 2, .p2 4 3 1291 2, .p2 8 17 269 2, .p2 5 2 587 23, .p2 5 2 3229 23, .s 2, .p3 6 11 19 3 2, .p2 3 2 71 7, .p2 6 7 359 3, .p2 5 2 281 23, .s 2, .s 2,
  .p3 5 2 61 53 23, .s 2, .s 1, .p2 8 7 6469 2, .p2 3 2 647 3, .p2 6 2 719 3, .s 1, .p1 4 2 6473, .s 2, .p3 24 13 7 5 2, .p2 21 11 1619 2, .p3 15 2 127 7 3, .s 2, .p3 4 6 31 23 2, .s 1, .p2 15 2 6481 7, .s 2, .s 2, .p2 6 5 1621 2, .p2 12 11 1297 2,
  .p2 18 2 23 3, .s 2, .p2 5 2 811 23, .p2 3 2 103 3, .s 1, .p2 8 17 6491 2, .s 2, .s 2, .p2 6 5 191 2, .p2 3 5 433 3, .p2 8 19 29 2, .p2 5 2 89 73, .p2 3 3 19 3, .p2 6 2 97 67, .p2 17 2 2383 5]

def C26 : List Entry := [
  .p2 4 5 197 2, .p2 6 5 3251 2, .p2 18 2 929 3, .p2 8 7 271 2, .p2 7 2 1301 23, .p1 3 2 3253, .p2 5 2 241 3, .p1 3 2 1627, .s 2, .s 2, .p2 3 2 383 17, .p2 6 5 37 2, .p3 18 3 167 61 3, .p2 6 5 3257 2, .s 2, .p2 3 3 181 3, .p2 5 2 23 7,
  .p2 27 2 3259 3, .p2 8 13 53 2, .s 1, .p1 3 2 6521, .p2 7 2 1087 23, .p2 3 2 593 11, .s 2, .s 2, .p2 5 2 251 23, .p2 6 2 107 61, .s 1, .p2 18 3 6529 3, .p2 3 2 653 3, .p2 4 5 311 2, .p2 6 5 71 2, .p2 8 19 139 2, .s 2, .s 2, .p2 4 3 43 2,
  .p2 6 2 2179 3, .s 2, .p2 4 3 503 2, .p2 3 2 109 3, .p2 5 2 211 31, .p2 10 11 3271 2, .p2 3 3 727 3, .s 2, .s 2, .s 1, .p2 7 2 6547 23, .p1 3 2 1637, .s 2, .s 1, .p2 15 3 6551 7, .s 1, .s 2, .p2 3 2 113 29, .s 2, .p3 10 19 149 23 2,
  .p1 47 2 7998061, .s 2, .p2 3 2 937 7, .p2 4 3 41 2, .p1 4 2 3, .s 1, .s 2, .p2 9 2 547 3, .s 2, .p3 14 5 67 7 2, .p2 16 5 241 2, .s 1, .p1 3 2 6569, .s 1, .p1 3 2 6571, .p2 28 3 23 2, .p2 24 13 313 2, .p2 3 2 173 19, .p2 3 3 263 5, .s 1,
  .p2 24 19 6577 2, .p2 4 5 23 2, .s 2, .s 1, .p1 3 2 6581, .p2 9 3 1097 3, .p2 24 13 227 2, .s 2, .p2 5 2 439 5, .p2 3 2 89 37, .p2 6 2 941 7, .s 2, .p2 8 13 599 2, .s 2, .p2 6 2 13 3, .s 2, .s 2, .p2 13 2 1423 157, .p2 16 3 1319 2, .p2 4 3 97 2,
  .s 2, .s 1, .p1 4 2 6599, .p2 6 26 3 2, .p2 11 2 149 23, .s 2, .p3 12 5 71 31 2, .p3 10 17 127 23 2, .p1 3 2 1321, .s 1, .p2 7 2 6607 23, .p3 15 13 59 7 2, .s 2, .p2 9 2 661 3, .p2 3 2 601 11, .p2 6 10 3 2, .p2 3 2 389 17, .p1 3 2 3307, .s 2,
  .p2 3 5 827 2, .p2 5 2 509 23, .s 1, .p1 6 2 6619, .s 2, .p2 8 17 2207 2, .p2 8 13 11 2, .p2 5 2 179 37, .p2 3 11 3 2, .p1 37 2 3961159, .p2 10 13 3313 2, .p2 16 5 47 2, .s 2, .s 2, .p3 3 2 17 13 3, .p2 6 17 349 2, .s 2, .s 2, .p3 5 2 107 31 23,
  .p2 10 3 1327 5, .s 1, .p2 7 2 6637 23, .p1 4 2 3319, .s 2, .s 2, .p2 4 3 229 2, .p2 9 2 61 3, .p2 8 17 73 2, .s 2, .p3 7 2 443 23 13, .p2 6 11 3323 2, .p1 47 2 7998061, .s 2, .p2 13 2 1423 109, .p3 3 3 19 7 5, .p2 3 2 739 3, .s 1, .s 2, .s 2,
  .s 2, .p2 5 11 23 2, .s 2, .s 1, .p1 3 2 6659, .s 1, .p2 24 13 6661 2, .p2 5 2 3331 23, .p1 3 2 2221, .s 2, .p3 4 3 43 31 2, .p2 3 3 101 3, .s 2, .s 2, .p2 3 2 19 3, .s 2, .p2 5 2 953 7, .s 1, .p1 3 2 6673, .p2 8 7 71 2, .s 2, .p2 9 5 1669 3,
  .p2 5 2 607 23, .s 1, .p2 11 2 6679 149, .p3 15 17 167 7 2, .p3 10 5 131 23 3, .p2 5 2 257 23, .p3 18 3 163 61 3, .p2 6 5 557 2, .s 2, .p1 3 2 3343, .p2 6 2 743 3, .s 1, .p1 6 2 6689, .s 1, .p1 3 2 6691, .p2 32 11 239 2, .p2 3 2 97 3,
  .p2 7 2 3347 23, .s 2, .p2 3 5 3 2, .p2 13 2 1423 181, .s 2, .p3 10 5 29 7 3, .s 1, .p1 5 2 6701, .s 1, .p2 8 7 6703 2, .p3 15 11 419 7 2, .p2 3 2 149 3, .p2 3 2 479 7, .s 2, .s 1, .s 2, .p3 12 13 61 23 2, .p2 13 2 2237 1423, .p2 5 2 839 23,
  .p2 26 2 1423 7, .s 2, .p2 3 2 79 17, .p2 3 2 73 23, .p2 10 2 2239 3, .s 1, .p2 8 13 6719 2, .s 2, .p3 6 34 47 3 2, .p2 8 13 3361 2, .p2 3 2 83 3, .s 2, .p2 3 2 269 5, .p3 5 2 59 23 19, .p2 7 2 31 7, .p2 3 5 29 2, .p1 3 2 2243, .s 2,
  .p2 3 2 127 53, .s 1, .p2 12 5 6733 2, .p2 3 5 37 7, .s 2, .s 1, .p2 8 7 6737 2, .p2 12 5 1123 2, .p2 6 5 293 2, .s 2, .p2 6 2 107 3, .p2 7 2 3371 23, .p2 3 3 613 11, .p2 20 11 23 2, .s 2, .p1 3 2 3373, .p3 5 2 173 23 13, .p2 5 2 241 7, .s 2,
  .p2 6 3 5 3]

def C27 : List Entry := [
  .p2 8 7 157 2, .p2 6 5 211 2, .p1 3 2 2251, .p2 3 2 307 11, .p2 6 2 193 7, .p2 18 3 563 3, .p3 30 11 233 3 2, .p3 15 2 109 31 7, .p2 3 2 751 3, .s 1, .p1 3 2 6761, .s 1, .p2 12 5 6763 2, .p2 3 2 89 19, .p3 6 23 41 3 2, .p2 16 3 241 2,
  .p2 17 2 2383 101, .p2 4 5 47 2, .s 2, .p2 8 7 677 2, .p2 3 2 61 37, .s 2, .s 2, .s 2, .s 2, .p2 4 3 11 2, .s 2, .s 1, .p2 15 2 6779 7, .s 1, .p1 5 2 6781, .p2 28 3 3391 2, .p2 3 5 7 3, .p2 10 11 53 2, .p2 12 11 23 2, .p3 10 11 29 3 2, .s 2,
  .p2 12 5 1697 2, .s 2, .s 1, .p2 8 7 6791 2, .s 1, .p1 5 2 6793, .p2 4 3 79 2, .p2 16 11 241 2, .p2 8 17 1699 2, .s 2, .p2 4 5 103 2, .p2 8 17 523 2, .p2 3 13 5 2, .p1 3 2 2267, .s 1, .p2 20 2 6803 23, .p2 5 3 7 3, .s 2, .p2 4 3 83 2,
  .p2 6 3 2269 3, .s 2, .s 2, .p2 6 2 227 3, .p2 5 2 139 7, .p2 6 5 131 2, .p2 4 5 757 2, .p1 3 2 3407, .s 2, .p2 10 19 71 2, .p2 5 2 401 23, .s 2, .p1 3 2 2273, .p3 5 3 31 23 5, .p2 5 2 359 23, .s 1, .s 2, .p2 12 5 853 2, .p2 3 2 7 3, .s 1,
  .p2 10 2 6827 23, .s 1, .p1 3 2 6829, .p2 4 3 683 2, .p2 5 2 23 3, .s 1, .s 2, .p3 6 10 67 3 2, .p2 12 13 1367 2, .p2 6 11 1709 2, .s 2, .s 2, .p2 5 3 977 7, .s 1, .p2 8 13 6841 2, .s 2, .s 2, .p2 3 2 59 29, .p2 10 2 37 5, .p2 13 2 1423 163,
  .p2 5 2 167 41, .p2 3 5 107 2, .s 2, .p2 3 3 137 5, .p3 4 5 31 23 2, .s 2, .p2 3 2 89 7, .p2 4 2 149 23, .p2 5 2 457 5, .s 1, .s 2, .p2 4 5 127 2, .s 2, .p2 4 3 7 2, .p2 13 2 2287 1423, .s 1, .p1 3 2 6863, .p2 12 10 3 2, .p2 6 11 1373 2,
  .p2 6 11 3433 2, .s 2, .s 1, .p2 8 13 6869 2, .s 1, .p1 3 2 6871, .p2 6 5 859 2, .s 2, .p2 8 19 491 2, .s 2, .p2 9 3 191 3, .s 2, .p3 5 2 181 23 19, .p2 5 2 2293 23, .p3 5 11 43 5 2, .p2 15 3 983 7, .s 1, .p2 8 13 6883 2, .p1 3 2 1721,
  .p2 4 31 3 2, .p2 5 2 313 23, .p2 8 23 97 2, .s 2, .p1 3 2 83, .p3 3 5 53 13 3, .p2 8 7 2297 2, .p1 37 2 3961159, .p3 14 19 113 61 2, .s 2, .p2 5 2 197 7, .p2 3 5 431 2, .p2 6 2 11 3, .s 1, .p1 3 2 6899, .s 2, .p2 48 5 241 2, .p3 6 11 29 7 2, .s 2,
  .p2 18 3 863 3, .s 2, .s 1, .p2 12 11 6907 2, .p3 14 17 157 23 2, .s 2, .s 1, .p1 3 2 6911, .p1 6 5 2, .p2 3 2 223 31, .p2 10 11 3457 2, .s 2, .s 1, .p1 6 2 6917, .p2 20 2 1153 23, .p3 3 2 37 17 11, .s 2, .p2 6 2 769 3, .p2 7 2 3461 23,
  .p2 3 2 43 7, .p1 37 2 3961159, .p3 7 3 277 23 5, .p1 3 2 3463, .p2 12 11 2309 2, .s 2, .s 2, .p2 13 3 1423 7, .p2 24 19 239 2, .p2 9 2 1733 3, .s 2, .s 2, .p2 29 2 389111 73, .p2 8 23 17 2, .p2 12 17 991 2, .p1 3 2 3469, .p2 4 7 257 2, .s 2,
  .p2 3 2 631 11, .s 2, .p1 37 2 3961159, .s 2, .p2 3 2 463 3, .s 1, .p1 5 2 6947, .s 1, .p1 3 2 6949, .p2 5 2 139 5, .p2 3 2 331 7, .s 2, .p2 8 13 409 2, .p2 18 2 61 3, .p3 5 2 107 23 5, .p2 3 2 47 37, .p2 5 2 773 3, .s 1, .s 2, .s 1, .p1 3 2 6961,
  .p2 6 5 59 2, .s 2, .p2 12 5 1741 2, .p2 3 2 199 7, .s 1, .p2 12 17 6967 2, .p2 3 5 67 2, .p2 8 7 101 2, .s 1, .p2 8 13 6971 2, .s 2, .p3 14 11 367 23 2, .p2 3 2 317 11, .p2 8 14 5 2, .s 1, .s 2, .p2 4 5 1163 2, .p2 3 2 997 7, .s 2, .p2 3 7 179 3,
  .s 1, .s 2, .p2 3 3 97 3, .s 2, .p2 14 5 499 2, .p2 8 7 137 2, .p2 12 5 1747 2, .p2 5 2 241 29, .s 1, .p1 3 2 6991, .s 2, .p2 8 13 3 2, .p2 5 2 269 23, .p3 15 5 1399 7 3, .s 1, .p1 6 2 6997, .s 2, .p2 4 7 2333 2, .s 1]

def C28 : List Entry := [
  .p1 3 2 7001, .p2 8 23 389 2, .p2 3 2 149 47, .p2 4 3 103 2, .p3 21 19 467 7 2, .p2 3 2 113 31, .p2 8 17 11 2, .s 2, .p2 5 2 163 43, .p2 6 11 701 2, .p2 3 2 41 3, .s 1, .p2 14 17 7013 2, .p3 10 13 167 7 2, .p2 3 2 61 23, .p2 18 3 877 3, .s 2, .s 1,
  .s 2, .s 2, .p2 3 2 59 7, .p2 15 2 3511 7, .p2 4 5 2341 2, .p2 5 11 439 2, .s 2, .s 1, .p2 8 19 7027 2, .s 2, .s 2, .p3 12 13 37 23 2, .p2 6 2 89 79, .s 2, .p2 3 2 541 13, .p1 3 2 3517, .p2 16 11 241 2, .p2 21 17 1759 2, .p2 5 2 227 31, .s 1, .s 2,
  .p1 4 3 2, .p2 6 2 2347 3, .s 1, .p1 5 2 7043, .p2 8 13 587 2, .p2 6 11 1409 2, .p2 8 7 271 2, .s 2, .p2 3 5 881 2, .s 2, .p2 16 37 241 2, .p2 5 2 641 23, .s 2, .p2 7 2 2351 23, .p1 3 2 3527, .s 2, .s 1, .s 2, .p1 4 2 3529, .p2 3 2 181 3,
  .p2 5 3 353 5, .p1 47 2 7998061, .s 2, .p2 32 5 1009 2, .p2 4 3 883 2, .p2 3 2 157 3, .p1 3 2 3533, .p3 14 5 191 37 2, .s 1, .s 2, .s 2, .p1 3 2 2357, .p2 8 29 17 2, .s 2, .s 2, .p2 3 3 283 5, .p2 9 2 61 3, .p2 6 2 337 3, .s 1, .p2 8 19 7079 2,
  .p2 12 29 59 2, .p2 5 2 97 73, .p2 35 2 3541 23, .p2 39 2 1423 787, .p2 5 2 23 7, .p2 4 3 109 2, .p2 5 2 1181 23, .p2 6 5 373 2, .p2 10 13 443 2, .p1 37 2 3961159, .p2 9 5 709 3, .p2 10 2 1013 7, .p2 6 2 197 3, .p2 3 2 173 41, .p2 6 5 3547 2,
  .p3 6 13 43 3 2, .p2 9 5 887 3, .p3 12 19 151 47 2, .s 2, .p2 3 2 229 31, .p2 3 2 71 5, .p2 16 5 263 2, .s 1, .s 2, .s 2, .p2 6 17 7 2, .p3 6 31 19 3 2, .p2 6 2 103 3, .s 1, .p2 18 2 7109 3, .s 2, .p2 3 2 547 13, .s 2, .p1 3 2 2371, .p2 9 2 3557 3,
  .s 2, .p2 4 5 593 2, .s 2, .p2 10 13 3559 2, .s 2, .s 1, .p1 4 2 7121, .p2 8 7 1187 2, .s 2, .p3 5 2 137 23 13, .p2 17 2 2383 5, .s 1, .s 2, .s 1, .p2 7 2 7129 23, .p3 3 2 31 23 3, .p2 15 3 2377 3, .s 2, .p2 20 2 1019 23, .p3 3 7 41 29 3,
  .p1 3 2 1427, .p2 3 5 223 2, .p3 10 3 61 23 3, .p1 47 2 7998061, .p2 4 3 11 2, .p3 5 2 23 7 5, .p2 3 2 193 37, .p2 6 5 3571 2, .p1 3 2 2381, .p2 32 5 47 2, .s 2, .p3 21 19 397 3 2, .s 2, .s 2, .p1 3 2 2383, .s 1, .p1 4 2 7151, .p2 16 5 241 2, .s 2,
  .s 2, .p3 5 5 53 5 3, .p2 8 13 1789 2, .p2 8 7 421 2, .s 1, .p1 5 2 7159, .p2 3 11 179 2, .p3 4 5 31 23 2, .s 2, .p3 5 2 29 23 19, .s 2, .p1 3 2 1433, .p1 3 2 3583, .s 2, .p2 7 3 7 2, .p2 3 2 107 67, .p2 3 2 239 3, .p2 3 2 101 71, .p2 12 13 163 2,
  .s 2, .p2 24 13 211 2, .p3 6 11 41 7 2, .s 1, .p2 30 13 7177 3, .p2 17 2 2383 97, .s 2, .s 2, .p2 4 3 167 2, .p3 7 2 23 7 3, .p2 7 2 653 23, .p2 6 5 449 2, .s 2, .s 1, .s 2, .p2 3 2 599 3, .p2 7 2 79 13, .s 2, .p3 5 6 47 23 3, .s 1, .s 2, .s 2,
  .s 2, .p2 8 23 257 2, .p2 6 3 2399 3, .p2 3 2 61 59, .p2 8 7 313 2, .s 2, .p2 3 2 379 19, .s 2, .p1 5 2 7, .p2 48 11 1801 2, .p2 8 13 131 2, .s 1, .s 2, .s 2, .p2 26 2 1423 3, .s 1, .p2 11 2 7211 149, .s 1, .p1 3 2 7213, .s 2, .p3 6 17 37 3 2,
  .p2 6 17 41 2, .s 2, .s 1, .p1 3 2 7219, .p2 6 29 19 2, .p2 3 2 83 29, .p2 7 2 157 23, .p2 4 3 233 2, .p2 3 2 43 7, .p2 3 3 17 5, .p2 6 13 3613 2, .p2 16 5 241 2, .s 1, .s 2, .p2 9 3 241 3, .p2 5 2 1033 7, .p2 14 5 113 2, .p2 8 13 2411 2, .s 2,
  .p3 36 2 1447 23 3, .s 1, .p1 6 2 7237, .s 2, .p2 6 2 127 3, .p2 3 11 181 2, .p2 5 2 557 23, .s 1, .p2 27 13 7243 3, .p1 3 2 1811, .p2 5 2 23 7, .s 1, .p2 15 2 7247 7, .p2 8 7 151 2, .s 2, .p2 4 6 5 2]

def C29 : List Entry := [
  .p1 3 2 2417, .s 1, .p1 3 2 7253, .p2 6 5 3 2, .s 2, .p2 6 13 907 2, .s 2, .p2 3 2 191 19, .p2 4 3 61 2, .s 2, .p1 47 2 7998061, .s 2, .p2 5 5 269 3, .s 2, .p2 4 3 1453 2, .p2 3 2 173 7, .p2 6 3 43 13, .p2 4 5 23 2, .s 2, .s 2, .p2 3 2 661 11,
  .p3 10 29 101 3 2, .p2 10 2 1039 7, .p1 4 2 3637, .p2 6 5 97 3, .p2 24 13 107 2, .s 2, .s 2, .p2 3 2 251 29, .s 2, .p2 3 2 809 3, .s 1, .p2 19 3 7283 7, .p2 3 2 607 3, .p1 37 2 3961159, .p1 3 2 3643, .p2 5 2 347 7, .p2 16 3 911 2, .p2 4 3 197 2,
  .p2 5 2 5 3, .p2 11 2 317 23, .p2 9 2 1823 3, .p3 3 3 17 13 3, .p2 6 5 521 2, .s 2, .s 1, .s 2, .p2 48 5 241 2, .p2 18 2 811 3, .p2 3 2 73 5, .p2 3 2 149 7, .p2 5 2 1217 23, .p3 12 5 109 67 2, .p3 10 29 83 23 2, .p2 4 11 487 2, .s 1, .p1 5 2 7307,
  .s 1, .p1 3 2 7309, .p3 14 37 43 23 2, .p2 18 7 2437 3, .p2 5 17 457 2, .p2 3 2 103 71, .p2 3 2 53 3, .pm 66 47 [149, 7, 3, 2], .p2 6 11 59 2, .p2 10 2 271 3, .s 2, .p2 20 2 563 23, .s 1, .p2 14 5 7321 2, .p2 5 2 523 7, .s 2, .p2 7 3 1831 2,
  .p2 3 3 293 5, .p2 3 3 37 3, .p2 6 5 431 2, .s 2, .s 2, .s 1, .p1 3 2 7331, .s 1, .s 2, .s 2, .s 2, .p2 3 5 131 7, .s 2, .p2 8 13 1223 2, .p2 32 5 179 2, .s 2, .p1 3 2 2447, .p2 6 5 3671 2, .p2 10 2 1049 7, .p2 3 23 3 2, .p2 3 2 113 13,
  .p2 8 7 3673 2, .s 2, .s 1, .p2 10 2 7349 23, .s 1, .p2 15 2 7351 7, .p2 9 5 919 3, .p2 3 2 43 3, .s 2, .s 2, .p2 3 2 613 3, .p2 5 2 1051 7, .p2 8 7 283 2, .p3 15 5 223 7 3, .s 2, .p2 8 7 433 2, .p2 10 2 409 3, .s 2, .p2 3 2 263 7, .p2 3 2 491 3,
  .p2 3 2 127 29, .s 2, .s 1, .s 2, .p2 48 13 241 2, .p2 6 3 7 3, .p2 8 7 97 2, .p3 10 2 101 73 23, .s 2, .p2 24 19 5 2, .p2 5 11 461 2, .p2 6 2 2459 3, .p3 7 2 31 23 7, .p2 8 7 157 2, .p3 14 11 41 3 2, .p2 3 2 61 11, .p2 6 5 3691 2, .p2 3 2 107 3,
  .s 2, .p2 3 2 211 7, .p2 4 5 1231 2, .p2 32 11 89 2, .p3 15 13 1847 7 2, .s 2, .p2 6 13 739 2, .p2 8 17 389 2, .s 1, .s 2, .p2 5 3 3697 23, .s 2, .p2 10 13 43 2, .p1 47 2 7998061, .s 2, .p2 3 2 151 7, .s 2, .p2 5 2 2467 23, .p2 6 5 3701 2,
  .p2 8 7 673 2, .p2 7 5 617 2, .p2 6 11 1481 2, .p1 4 2 23, .p2 5 2 823 3, .p2 8 13 463 2, .p2 3 2 239 31, .s 1, .p1 3 2 7411, .s 2, .s 2, .p2 12 5 337 2, .p2 5 5 1483 5, .s 1, .p2 12 11 7417 2, .p1 4 2 3709, .p2 32 5 2473 2, .p2 16 3 241 2,
  .p2 6 2 181 41, .p2 5 2 1237 23, .p2 3 2 571 13, .p1 6 5 2, .p2 5 2 5 3, .p2 8 13 79 2, .s 2, .p2 4 5 619 2, .p2 5 2 23 19, .p2 14 11 743 2, .p2 5 2 2477 23, .s 1, .s 2, .s 2, .s 2, .p2 6 17 13 2, .s 2, .s 2, .s 2, .s 2, .p2 5 2 1063 7, .s 2,
  .p2 48 5 827 2, .p2 24 13 1861 2, .s 2, .p3 10 11 73 3 2, .p3 14 5 677 23 2, .s 2, .p2 8 7 191 2, .s 1, .p2 10 2 7451 23, .p3 19 3 23 7 3, .s 2, .s 2, .s 2, .s 1, .p2 12 11 7457 2, .s 1, .p1 5 2 7459, .s 2, .p2 8 13 829 2, .s 2, .p3 15 3 439 7 3,
  .p2 3 11 311 2, .s 2, .p2 8 7 3733 2, .s 2, .s 2, .p3 12 5 97 7 2, .s 2, .p2 6 11 241 2, .p2 5 13 467 2, .p2 3 2 53 47, .p3 6 5 101 37 2, .p2 48 17 241 2, .s 1, .p2 15 2 7477 7, .p2 10 11 3739 2, .s 2, .s 1, .p1 4 2 7481, .p2 28 5 23 2, .s 2,
  .p2 4 3 1871 2, .p2 11 2 499 149, .s 1, .s 2, .s 1, .s 2, .p2 4 3 107 2, .p2 4 5 227 2, .p2 7 3 1873 2, .s 2, .p2 4 11 1249 2, .p2 7 2 1499 23, .p2 28 3 937 2, .p3 14 5 7 3 2, .s 1, .p1 4 2 7499, .s 2]

def C30 : List Entry := [
  .p2 16 3 577 2, .p3 5 2 31 23 11, .s 2, .s 2, .p3 24 17 79 3 2, .s 1, .p1 5 2 7507, .p1 3 2 1877, .p2 4 19 2503 2, .s 2, .p2 3 2 37 7, .s 2, .p2 3 2 683 11, .s 2, .s 2, .s 1, .p2 12 13 7517 2, .p2 5 2 179 7, .p3 12 5 103 73 2, .p2 4 3 47 2,
  .p2 6 2 109 3, .s 1, .p1 3 2 7523, .p2 4 7 23 2, .p3 6 11 43 7 2, .p3 5 2 71 53 23, .p2 17 2 2383 193, .s 1, .p2 15 3 7529 7, .p2 3 3 251 3, .p3 15 2 443 7 3, .p2 5 2 269 7, .s 2, .p1 3 2 3767, .p3 6 19 137 3 2, .s 1, .p2 14 5 7537 2,
  .p2 10 11 3769 2, .p2 4 13 359 2, .s 1, .p2 19 2 7541 7, .p2 9 3 419 3, .p1 47 2 7998061, .p3 3 13 41 23 2, .s 2, .s 1, .p1 6 2 7547, .s 1, .p2 22 2 7549 149, .s 2, .p2 24 13 839 2, .p2 7 3 59 2, .s 2, .s 2, .p1 3 2 1511, .p2 6 17 1889 2,
  .p2 8 7 229 2, .s 1, .p1 3 2 7559, .s 1, .p2 16 3 7561 2, .p2 6 5 199 2, .s 2, .s 2, .p2 3 2 89 17, .p2 16 5 241 2, .s 2, .p3 5 13 43 23 2, .p2 6 3 29 3, .p2 7 2 757 23, .p2 4 2 113 67, .s 1, .p2 14 11 7573 2, .s 2, .p3 7 2 101 23 5, .s 1,
  .p1 6 2 7577, .s 2, .p3 3 2 53 13 11, .p2 6 11 379 2, .p2 3 3 19 7, .s 1, .p1 3 2 7583, .p3 5 11 79 23 2, .s 2, .p1 3 2 3793, .s 2, .s 1, .p1 3 2 7589, .s 1, .p1 5 2 7591, .s 2, .s 2, .p2 7 3 3797 23, .p2 3 2 31 7, .p2 16 5 241 2, .p2 8 13 107 2,
  .s 2, .p2 3 2 149 3, .p2 3 11 5 2, .p2 4 3 691 2, .s 1, .s 2, .p2 8 13 1901 2, .p2 7 2 23 13, .s 1, .p2 12 11 7607 2, .s 2, .s 2, .s 2, .p2 4 5 59 2, .p2 12 13 173 2, .s 2, .p2 10 2 47 3, .p2 12 11 1523 2, .p2 6 13 7 2, .p1 37 2 3961159,
  .p2 5 2 293 23, .s 2, .s 1, .p2 10 2 7621 23, .s 2, .s 2, .p2 8 7 953 2, .p2 4 3 5 2, .p3 6 11 41 3 2, .p2 6 5 263 2, .p2 20 2 1907 23, .p2 10 3 2543 3, .p2 12 17 109 2, .p2 3 2 587 13, .p3 7 11 53 23 2, .p2 20 2 449 23, .p2 4 3 347 2,
  .p2 5 3 509 5, .p2 10 2 83 23, .s 2, .s 1, .p1 5 2 7639, .s 2, .p2 3 2 283 3, .s 1, .p1 3 2 7643, .p2 3 5 7 3, .p2 3 2 139 11, .p2 9 2 3823 3, .p2 6 2 2549 3, .s 1, .s 2, .p2 6 11 3 2, .p2 10 2 1093 7, .p2 10 13 1913 2, .p2 5 2 2551 23, .s 2,
  .p1 3 2 1531, .p2 6 17 3 2, .p2 16 3 241 2, .p2 4 3 547 2, .p2 6 2 37 3, .p2 5 2 383 5, .p2 3 2 163 47, .p2 7 2 1277 23, .p2 5 2 97 79, .p2 3 17 479 2, .p2 8 23 73 2, .p1 3 2 3833, .p2 8 47 11 2, .s 1, .s 2, .s 2, .p2 6 2 2557 3, .s 1, .s 2,
  .p2 3 7 1279 3, .p2 6 11 307 2, .p2 4 3 101 2, .p2 12 11 853 2, .s 2, .p2 4 3 1097 2, .s 1, .p1 6 2 7681, .s 2, .p2 8 7 197 2, .s 2, .s 2, .s 1, .s 2, .p2 4 3 31 2, .p2 3 3 233 3, .s 1, .p1 4 2 7691, .s 2, .s 2, .p1 3 2 3847, .p2 3 2 19 3,
  .p2 6 23 37 2, .p2 32 7 179 2, .s 1, .s 2, .p3 3 13 7 5 2, .p2 4 5 151 2, .s 1, .p1 3 2 7703, .p2 3 2 107 3, .p2 5 2 67 23, .p2 9 3 3853 3, .s 2, .s 2, .p2 3 2 593 13, .p2 6 2 257 3, .p2 11 2 701 149, .s 2, .p2 30 5 857 3, .s 2, .s 2, .s 1,
  .p2 7 2 7717 23, .s 2, .p3 10 2 83 31 3, .p3 21 19 193 7 2, .p2 8 13 1103 2, .s 1, .p2 24 13 7723 2, .p2 42 29 1931 2, .s 2, .s 1, .p1 5 2 7727, .p2 3 5 7 2, .p2 5 2 131 59, .p2 24 13 773 2, .p2 10 3 859 3, .s 2, .s 2, .p2 4 7 1289 2, .s 2,
  .p2 3 5 967 2, .p2 5 3 2579 23, .p2 8 7 73 2, .s 2, .s 1, .p1 5 2 7741, .p2 5 2 79 7, .s 2, .p2 3 13 11 2, .p2 6 11 1549 2, .p2 3 2 1291 3, .p3 27 2 359 127 3, .p2 4 3 149 2, .p2 6 2 7 3, .p2 3 2 31 5]

def C31 : List Entry := [
  .p2 3 2 337 23, .s 1, .p2 18 3 7753 3, .s 2, .p3 4 7 47 23 2, .s 1, .p2 12 13 7757 2, .s 1, .p2 8 7 7759 2, .p2 3 11 97 2, .p2 3 2 199 3, .p2 21 5 3881 2, .p2 4 3 1109 2, .p2 3 2 647 3, .p2 10 3 1553 5, .p3 21 29 353 7 2, .p3 14 5 863 3 2,
  .p2 5 3 971 23, .p2 3 2 457 17, .s 2, .p2 6 11 409 2, .p2 8 13 67 2, .p2 5 2 2591 23, .p2 7 2 23 13, .s 2, .p2 4 7 3 2, .s 2, .p2 5 2 3889 23, .p2 6 2 2593 3, .p2 6 11 389 2, .p2 3 2 251 31, .p2 56 17 1297 2, .s 2, .p2 5 2 139 7, .s 2,
  .p2 8 13 229 2, .s 2, .s 1, .p1 5 2 7789, .p3 3 2 41 19 3, .p2 3 2 53 7, .s 1, .p1 5 2 7793, .p1 37 2 3961159, .s 2, .p1 3 2 1949, .s 2, .p3 10 11 557 7 2, .s 2, .p2 12 19 3 2, .p2 3 2 269 29, .p3 6 5 83 47 2, .s 2, .p2 21 5 1951 2,
  .p2 24 13 223 2, .p2 9 2 1301 3, .p2 17 2 2383 211, .s 2, .s 2, .s 2, .p2 6 2 107 73, .p3 5 2 31 7 3, .s 2, .p2 5 2 3907 23, .p2 3 5 521 3, .s 1, .p2 30 3 7817 3, .s 2, .p3 30 2 1117 7 3, .p2 4 3 23 2, .p2 18 2 79 3, .s 1, .p2 24 13 7823 2,
  .p2 9 2 163 3, .p2 3 2 313 5, .p3 6 11 43 7 2, .p2 8 7 2609 2, .s 1, .s 2, .s 2, .p2 16 3 241 2, .p2 24 31 11 2, .p2 4 5 373 2, .s 2, .p2 5 3 1567 5, .p2 10 29 653 2, .p2 8 7 461 2, .p2 15 2 3919 7, .s 2, .s 1, .p1 3 2 7841, .p2 6 2 1307 3,
  .p2 5 2 31 23, .p2 4 3 53 2, .s 2, .p2 6 11 3923 2, .p3 5 2 59 23 7, .p2 3 2 109 3, .p2 5 2 167 47, .s 2, .p2 6 2 2617 3, .s 1, .s 2, .p3 3 3 17 7 3, .p2 8 7 1571 2, .p2 3 5 491 2, .p2 5 2 97 3, .p2 5 2 3929 23, .p2 3 2 271 29, .p2 28 11 23 2,
  .p2 8 23 1123 2, .p2 8 7 3931 2, .p1 3 2 2621, .p2 6 5 983 2, .p3 5 2 23 11 5, .s 1, .p2 7 2 7867 23, .s 2, .s 2, .p2 5 2 787 5, .p2 3 2 463 17, .s 1, .s 2, .p3 5 2 127 31 23, .p2 6 2 5 3, .s 1, .p1 5 2 7877, .s 1, .p1 3 2 7879, .p2 4 3 197 2,
  .p2 8 13 71 2, .s 1, .p1 5 2 7883, .p2 3 2 73 3, .p1 37 2 3961159, .p2 15 2 3943 7, .p3 30 26 239 3 2, .p3 5 11 29 23 2, .s 2, .s 2, .p2 3 2 607 13, .p2 5 2 1973 23, .s 2, .p2 5 2 3947 23, .p2 12 11 1579 2, .p2 8 13 47 2, .s 2, .p2 5 2 359 23,
  .p2 8 7 2633 2, .s 1, .p1 4 2 7901, .p2 8 13 439 2, .p2 8 13 1129 2, .s 2, .p3 8 13 31 5 2, .s 1, .p1 5 2 7907, .p2 3 2 659 3, .s 2, .p3 5 3 113 7 5, .p2 4 5 293 2, .p2 6 5 43 2, .s 2, .p3 21 5 1319 7 2, .s 2, .p1 3 2 1979, .p3 10 3 29 7 3, .s 1,
  .p2 24 19 7919 2, .p2 3 17 3 2, .p2 8 7 89 2, .s 2, .p2 4 5 139 2, .p2 3 2 283 7, .p2 3 2 317 5, .s 1, .s 2, .p2 20 11 991 2, .s 2, .s 2, .p2 8 13 11 2, .s 1, .p2 7 2 7933 23, .p2 5 2 3967 23, .p1 5 2 23, .s 1, .p2 8 29 7937 2, .p2 12 5 3 2, .s 2,
  .p3 10 11 397 5 2, .p2 46 2 2647 1259, .p2 6 5 19 2, .s 2, .s 2, .p2 5 2 227 7, .p2 8 7 137 2, .p2 14 5 883 2, .s 1, .p1 3 2 7949, .s 1, .p1 3 2 7951, .p2 14 5 71 2, .p2 4 5 241 2, .p3 6 5 97 41 2, .s 2, .p2 6 11 3 2, .p2 16 3 241 2,
  .p2 3 2 173 23, .p2 12 5 379 2, .p3 5 5 199 23 5, .p2 6 11 419 2, .s 1, .p1 3 2 7963, .s 2, .s 2, .p2 3 2 569 7, .p2 6 5 257 2, .p2 20 13 23 2, .p2 3 3 613 13, .s 2, .p2 6 2 2657 3, .p2 5 2 1993 23, .s 2, .p2 4 7 443 2, .p3 6 13 29 3 2,
  .p2 6 11 997 2, .s 2, .s 2, .s 2, .p2 4 13 23 2, .p2 11 2 347 23, .p2 8 19 307 2, .p2 7 2 887 23, .p2 12 5 499 2, .p1 3 2 1597, .p2 16 7 11 2, .s 2, .p2 10 13 1997 2, .p1 3 2 2663, .p3 6 23 47 3 2, .p2 4 3 131 2, .s 1, .s 2, .p2 4 3 571 2,
  .p3 8 7 41 5 2, .p2 9 3 1999 3, .s 2, .s 2, .s 2, .p2 5 37 5 2]

def C32 : List Entry := [
  .p2 16 5 241 2, .p2 27 2 4001 3, .p2 29 2 389111 151, .s 2, .s 2, .p1 3 2 4003, .p2 8 13 157 2, .s 1, .p1 5 2 8009, .s 1, .p1 3 2 8011, .p2 5 2 2003 23, .p2 14 11 2671 2, .p2 5 2 4007 23, .p2 8 17 229 2, .s 1, .p1 5 2 8017, .p2 3 2 211 19,
  .p1 3 3 3, .p2 9 7 401 3, .p3 10 17 617 23 2, .s 2, .s 2, .p2 3 11 59 2, .s 2, .p2 5 2 4013 23, .p2 24 17 349 2, .p3 5 2 223 23 3, .s 2, .p2 4 3 73 2, .p2 10 5 2677 3, .p2 6 5 251 2, .p2 4 3 277 2, .s 2, .p2 27 2 1607 3, .p3 9 2 61 7 3, .s 2, .s 1,
  .p2 18 2 8039 3, .s 2, .p3 3 2 43 17 11, .s 2, .p2 17 2 2383 383, .s 2, .p2 8 13 1609 2, .p2 8 7 149 2, .p2 12 11 619 2, .s 2, .p2 4 7 2683 2, .s 2, .p2 8 7 97 2, .s 1, .p2 10 2 8053 23, .p1 4 2 4027, .p3 14 17 179 3 2, .p2 6 13 53 2,
  .p2 5 2 1151 7, .s 1, .p1 5 2 8059, .s 2, .p2 14 5 2687 2, .p3 21 5 139 7 2, .s 2, .p2 7 5 7 2, .p2 7 2 1613 23, .p2 4 3 109 2, .p2 56 17 2689 2, .s 1, .p1 3 2 8069, .p3 7 17 269 23 2, .p2 21 2 1153 7, .p2 6 5 1009 2, .p2 4 5 23 2,
  .p3 7 3 367 23 2, .p3 10 2 23 19 5, .p2 5 3 673 23, .p2 8 19 197 2, .s 2, .p2 15 2 2693 3, .s 1, .p1 5 2 8081, .p2 6 2 449 3, .s 2, .s 2, .p2 15 6 7 3, .s 1, .p1 6 2 8087, .s 1, .p1 3 2 8089, .p2 56 19 809 2, .p3 10 7 31 29 3, .s 1, .p1 3 2 8093,
  .p2 4 7 71 2, .p2 6 13 1619 2, .p2 3 5 23 2, .p2 12 19 2699 2, .s 2, .s 2, .s 1, .p2 15 2 8101 7, .p2 40 17 4051 2, .p2 3 2 73 37, .p2 6 5 1013 2, .s 2, .p2 8 17 193 2, .s 2, .p2 8 17 2027 2, .p2 6 3 53 3, .s 1, .p1 4 2 8111, .p2 6 5 13 2, .s 2,
  .p2 6 5 4057 2, .p3 15 2 541 7 3, .s 1, .s 2, .p3 14 17 41 3 2, .p1 37 2 3961159, .p3 15 11 29 7 2, .p1 3 2 2707, .s 1, .p2 11 2 8123 149, .s 2, .p2 3 2 13 5, .p2 24 13 239 2, .s 2, .p1 16 3 2, .p2 3 3 739 11, .s 2, .p3 20 11 173 23 2,
  .p3 5 2 107 23 19, .s 2, .p2 8 17 83 2, .s 2, .p2 3 11 113 3, .p2 8 7 103 2, .p2 3 2 313 13, .p2 4 17 2713 2, .p3 3 13 37 11 2, .p2 5 2 1163 7, .p2 5 2 59 23, .p2 11 2 479 149, .s 2, .p2 8 7 181 2, .s 1, .p2 14 5 8147 2, .p2 8 19 97 2,
  .p2 6 5 281 2, .p2 12 11 163 2, .p2 48 5 241 2, .p2 5 2 1019 23, .p3 14 19 263 31 2, .s 2, .p2 3 2 233 7, .p2 5 2 2039 23, .p3 33 2 2719 149 3, .p2 15 2 4079 7, .s 2, .s 1, .p1 3 2 8161, .p3 10 17 53 7 2, .s 2, .p3 9 2 157 61 3, .p3 6 11 71 3 2,
  .s 1, .p1 6 2 8167, .s 2, .p3 22 5 389 149 2, .s 1, .p1 3 2 8171, .p3 7 11 227 23 2, .p2 7 2 743 23, .s 2, .s 2, .p2 6 11 73 2, .p3 8 7 37 17 2, .s 1, .p1 3 2 8179, .p2 3 19 409 2, .p2 3 2 101 3, .p2 8 13 4091 2, .p2 8 13 167 2, .p2 8 7 11 2,
  .p2 6 11 1637 2, .p1 3 2 4093, .p2 32 7 2729 2, .p2 3 2 89 23, .p3 30 17 431 3 2, .s 1, .p1 6 2 8191, .p1 10 11 2, .p2 12 5 2731 2, .s 2, .s 2, .p2 4 5 683 2, .p2 5 2 1171 7, .p1 3 2 4099, .p2 3 2 911 3, .p2 8 7 5 2, .p2 3 2 139 59,
  .p2 10 13 1367 2, .s 2, .p2 4 3 293 2, .p2 3 2 547 3, .p2 5 2 373 23, .p3 14 5 283 29 2, .s 1, .p1 5 2 8209, .p2 3 3 821 3, .p2 5 2 23 7, .s 2, .p3 14 11 191 43 2, .s 2, .s 2, .p2 3 5 79 2, .p1 37 2 3961159, .s 1, .s 2, .s 1, .p1 6 2 8221,
  .p2 6 5 4111 2, .p2 15 5 2741 3, .p2 8 17 257 2, .p2 3 2 47 7, .p2 3 2 457 3, .p2 8 13 433 2, .p2 3 2 17 11, .p2 18 3 211 3, .s 1, .p1 5 2 8231, .s 1, .p1 5 2 8233, .p2 5 2 179 23, .s 2, .s 1, .s 2, .s 2, .p2 3 2 107 7, .p2 12 29 103 2,
  .p2 4 5 67 2, .s 1, .p2 24 13 8243 2, .p2 6 7 229 3, .p3 14 19 97 23 2, .p2 3 2 31 7, .p2 5 2 2749 23, .p2 3 5 1031 2, .p3 24 19 113 73 2, .p3 7 19 23 5 2]

def C33 : List Entry := [
  .p2 6 2 223 37, .p2 12 13 2063 2, .s 2, .s 2, .p2 3 3 127 13, .p3 5 11 43 23 2, .p2 6 5 359 2, .s 2, .p2 10 13 2753 3, .s 2, .p2 6 13 751 2, .s 1, .s 2, .s 2, .p2 26 2 1423 29, .p1 3 2 4133, .s 2, .s 1, .p1 5 2 8269, .p2 3 3 827 3, .p2 6 2 919 3,
  .s 1, .s 2, .p2 3 3 197 7, .p2 12 11 331 2, .p2 6 19 2069 2, .p2 8 7 89 2, .s 2, .p2 11 2 487 149, .p2 5 2 23 3, .p2 8 19 13 2, .s 2, .p2 24 23 251 2, .s 2, .s 2, .s 1, .p2 7 2 8287 23, .p2 3 5 7 2, .s 2, .s 1, .p2 30 5 8291 3, .s 1, .s 2,
  .p2 4 3 29 2, .s 2, .s 1, .p2 14 5 8297 2, .s 2, .p2 48 11 241 2, .p2 25 2 12911 5, .p2 8 19 2767 2, .p2 7 2 593 7, .p2 8 7 19 2, .p2 8 17 173 2, .s 2, .p1 4 2 4153, .p2 6 3 71 3, .p2 3 2 67 31, .s 2, .s 1, .p1 3 2 8311, .s 2, .p3 5 2 163 23 17,
  .p2 6 5 4157 2, .p2 4 3 1663 2, .s 1, .p2 20 2 8317 23, .p2 8 13 4159 2, .s 2, .p2 5 19 5 2, .p2 3 2 157 53, .s 2, .s 2, .s 2, .p3 5 3 37 5 3, .p2 3 2 181 23, .p2 5 2 757 23, .s 1, .p1 5 2 8329, .s 2, .p2 6 2 2777 3, .p2 8 13 2083 2,
  .p2 5 2 641 23, .s 2, .s 2, .p2 4 3 521 2, .p2 15 2 397 7, .p3 7 3 379 23 2, .p2 8 13 269 2, .p2 3 3 139 3, .p2 26 2 1423 439, .p3 12 13 97 43 2, .p2 8 17 3 2, .s 2, .p1 3 2 1669, .p2 3 3 107 3, .s 2, .p2 10 11 2087 2, .p2 10 2 23 11, .s 2,
  .p2 5 2 1193 7, .s 1, .p2 12 5 8353 2, .p1 3 2 4177, .p2 7 2 557 23, .p2 6 13 2089 2, .s 2, .p2 3 2 199 7, .p2 13 2 1423 643, .p2 4 3 23 2, .p2 11 2 929 149, .s 1, .s 2, .p2 4 7 41 2, .p3 21 11 239 7 2, .p3 9 2 89 61 3, .p2 10 5 2789 3, .s 1,
  .p1 5 2 8369, .s 2, .p2 6 13 761 2, .s 2, .p2 4 5 2791 2, .p3 30 17 79 3 2, .p2 5 2 67 5, .s 1, .s 2, .s 2, .p2 3 2 7 3, .s 2, .p2 3 2 29 17, .p2 16 5 241 2, .s 2, .p2 5 13 131 2, .p3 4 7 43 23 2, .s 1, .p1 5 2 8387, .s 1, .s 2, .p2 4 3 839 2,
  .p1 3 2 2797, .p2 6 5 1049 2, .p3 14 29 109 7 2, .p2 18 2 1399 3, .p3 6 11 73 3 2, .p2 18 2 2099 3, .p2 5 2 311 3, .p3 14 11 23 13 2, .s 2, .p2 3 13 7 2, .p2 3 2 271 31, .p2 14 5 4201 2, .s 2, .p3 7 3 191 23 2, .p2 5 5 41 5, .p2 3 2 467 3, .s 2,
  .p2 4 3 1051 2, .p2 6 5 2803 3, .p2 5 2 29 5, .p2 3 2 647 13, .s 2, .p3 12 5 179 47 2, .s 2, .s 2, .p2 5 11 263 2, .p3 21 5 443 7 2, .s 1, .p2 35 2 8419 23, .p2 3 11 421 2, .p2 13 2 1423 401, .s 1, .p2 24 17 8423 2, .p2 6 5 3 2, .s 2,
  .p2 3 2 383 11, .p2 12 13 53 2, .s 1, .p1 6 2 8429, .s 1, .p2 14 5 8431 2, .p3 5 11 31 23 2, .s 2, .p2 21 5 4217 2, .s 2, .p2 6 13 3 2, .p3 5 2 59 23 13, .p2 18 5 4219 3, .p2 4 11 97 2, .p2 14 11 211 2, .p2 3 2 367 23, .s 1, .p2 7 2 8443 23,
  .p2 4 3 2111 2, .p2 5 2 563 5, .s 1, .s 2, .s 2, .s 2, .p2 3 3 13 5, .p2 15 2 313 3, .p2 5 2 2113 23, .p2 4 2 107 79, .p2 5 2 1409 23, .s 2, .p2 6 11 151 2, .p2 6 3 2819 3, .p1 3 2 4229, .s 2, .s 1, .p2 14 5 8461 2, .p2 5 2 4231 23,
  .p3 4 5 31 23 2, .p2 8 7 23 2, .p2 5 2 1693 5, .s 1, .s 2, .s 2, .p2 20 2 941 23, .p2 6 19 11 2, .p2 8 7 197 2, .p2 6 5 353 2, .s 2, .p2 12 5 223 2, .p2 3 2 113 3, .p3 10 11 163 23 2, .s 2, .p2 3 3 157 3, .p2 32 5 139 2, .p2 12 11 53 2,
  .p2 4 5 257 2, .s 2, .p2 3 2 499 17, .s 2, .s 2, .p1 4 2 4243, .p2 7 2 41 23, .s 2, .p2 17 2 2383 653, .s 2, .p2 3 2 1213 7, .s 2, .p3 10 5 149 23 3, .s 2, .p1 3 2 1699, .p2 3 5 3 2, .p3 14 5 293 29 2, .s 2, .s 2, .s 1]

def C34 : List Entry := [
  .p1 3 2 8501, .p2 6 2 109 3, .p1 37 2 3961159, .p2 4 3 1063 2, .p1 3 3 3, .p2 9 2 4253 3, .p2 29 2 389111 181, .p2 14 11 709 2, .p2 3 2 127 67, .p2 4 3 23 2, .p2 5 2 2837 23, .s 1, .p1 3 2 8513, .p2 3 2 43 3, .s 2, .p2 5 2 2129 23, .p2 6 2 167 3,
  .p2 10 13 4259 2, .p2 3 2 1217 7, .s 1, .p1 6 2 8521, .p2 5 2 4261 23, .p2 7 2 947 23, .p1 3 2 2131, .s 2, .s 1, .p2 12 17 8527 2, .p2 3 5 41 2, .p2 7 2 2843 23, .p3 21 11 853 7 2, .p2 3 2 449 19, .p3 14 31 79 3 2, .s 2, .p3 10 11 251 23 2,
  .p2 3 2 569 3, .s 1, .p2 10 2 8537 23, .s 1, .p2 7 2 8539 23, .p2 4 3 61 2, .p2 8 7 73 2, .s 1, .s 2, .p2 3 17 89 2, .s 2, .p1 4 2 4273, .s 2, .p2 12 5 2137 2, .p2 4 2 103 83, .s 2, .p2 3 2 503 17, .p2 6 5 1069 2, .p2 5 2 2851 23, .s 2,
  .p2 3 2 59 29, .p2 6 13 3 2, .p3 15 2 199 43 7, .p2 3 2 389 11, .s 2, .s 2, .p2 11 2 1223 149, .s 1, .p2 15 2 8563 7, .s 2, .p2 12 17 571 2, .p2 5 2 4283 23, .p2 5 2 659 23, .s 2, .s 2, .p2 6 11 857 2, .p1 3 2 2857, .s 1, .p2 42 5 8573 2,
  .p2 6 2 1429 3, .p2 7 2 7 5, .p1 4 3 2, .p2 7 2 953 23, .p2 10 11 4289 2, .p2 6 5 373 2, .s 1, .p2 21 2 8581 7, .p3 10 17 613 7 2, .s 2, .p2 12 5 37 2, .p3 6 22 101 3 2, .p2 3 5 53 3, .p2 12 13 277 2, .p2 3 2 113 19, .p2 3 2 409 7, .p2 3 2 859 3,
  .p2 4 3 71 11, .s 2, .s 2, .p1 4 2 4297, .s 2, .s 1, .p1 5 2 8597, .s 1, .p1 3 2 8599, .p2 12 11 43 2, .p3 6 2 61 47 3, .p2 16 3 241 2, .p2 19 2 1229 7, .p2 8 7 239 2, .p2 6 11 1721 2, .p2 3 3 331 13, .p2 6 2 151 3, .s 1, .p1 3 2 8609, .s 2,
  .p3 18 2 109 79 3, .p2 14 5 2153 2, .p2 3 11 29 3, .p3 6 5 73 59 2, .p2 20 2 1723 23, .p2 5 2 359 23, .p2 12 17 1231 2, .p2 3 2 139 31, .p2 3 5 13 3, .p2 3 13 431 2, .p2 4 3 233 2, .s 1, .s 2, .p2 6 5 7 2, .p2 5 3 23 5, .s 1, .p2 12 11 8627 2,
  .s 1, .p1 5 2 8629, .s 2, .p3 21 2 137 7 3, .s 2, .p2 4 2 97 89, .p2 3 5 1439 3, .s 2, .p3 5 2 127 23 17, .p2 5 2 2879 23, .p2 5 3 617 7, .p2 5 2 163 53, .s 1, .p2 10 2 8641 23, .s 2, .s 2, .s 2, .s 2, .s 1, .p1 6 2 8647, .p2 3 5 47 2,
  .p2 5 2 31 3, .p2 5 2 173 5, .p3 28 3 211 23 2, .p2 8 17 103 2, .s 2, .p2 6 5 4327 2, .s 2, .p2 21 17 541 2, .s 2, .p3 30 11 7 3 2, .p2 8 13 1237 2, .p2 6 11 433 2, .p1 3 2 2887, .s 1, .p1 5 2 8663, .p2 4 26 19 2, .p1 3 2 1733, .p2 3 2 619 7, .s 2,
  .s 1, .s 2, .p2 5 2 17 5, .p2 14 2 23 13, .s 2, .p3 14 11 59 7 2, .p2 5 2 4337 23, .p2 3 2 347 5, .s 1, .p1 6 2 8677, .p1 3 2 4339, .p2 4 7 263 2, .s 1, .p1 3 2 8681, .p2 56 37 1447 2, .s 2, .p3 5 2 167 23 13, .s 2, .p2 3 2 101 43, .s 2, .s 1,
  .p2 7 2 8689 23, .p3 3 2 79 11 3, .p2 5 2 2897 23, .s 1, .p2 27 3 8693 3, .s 2, .p1 37 2 3961159, .p2 3 5 1087 2, .s 2, .s 1, .p2 12 5 8699 2, .p3 9 2 61 29 3, .p2 3 2 113 7, .p3 10 17 229 23 2, .p2 5 3 967 3, .p2 5 13 23 2, .p1 3 2 1741, .s 1,
  .p2 7 2 8707 23, .s 2, .p2 12 5 2903 2, .p3 14 17 67 13 2, .p3 15 2 281 31 7, .s 1, .p2 7 2 8713 23, .p2 5 2 4357 23, .p2 4 11 83 2, .p1 3 2 2179, .p2 14 3 379 23, .s 1, .s 2, .p2 12 11 109 2, .p2 3 2 19 3, .p2 16 3 241 2, .s 2, .p2 4 7 727 2,
  .s 2, .p2 6 11 4363 2, .s 2, .p2 14 11 1091 2, .s 2, .s 1, .p2 15 2 8731 7, .s 2, .p2 3 2 71 41, .p2 9 2 397 3, .p2 20 2 1747 23, .s 1, .p1 6 2 8737, .p2 3 2 257 17, .p2 5 2 971 3, .s 1, .p1 4 2 8741, .s 2, .p2 5 2 1249 7, .s 2, .p3 3 2 53 11 3,
  .s 1, .s 2, .s 2, .s 2, .p2 3 2 7 5]

def C35 : List Entry := [
  .p2 5 2 2917 23, .s 1, .p1 5 2 8753, .s 2, .p3 14 11 103 23 2, .p2 3 5 199 2, .s 2, .s 2, .p2 3 2 461 19, .s 1, .p1 6 2 8761, .p2 24 17 337 2, .p2 3 2 127 3, .p3 10 11 313 7 2, .s 2, .p2 10 2 487 3, .p2 7 2 797 23, .p1 4 3 2, .p2 4 11 79 2, .s 2,
  .p2 5 2 179 7, .p1 37 2 3961159, .p2 3 2 283 31, .p2 8 7 107 2, .s 2, .p2 6 19 1097 2, .p2 6 2 131 67, .s 1, .p2 12 5 8779 2, .p2 9 2 439 3, .p2 5 2 2927 23, .s 1, .p1 3 2 8783, .p2 29 2 389111 61, .p3 18 3 251 61 3, .p2 3 2 191 23,
  .p2 13 2 1423 29, .s 2, .p3 4 3 47 23 2, .s 2, .p2 55 2 149 23, .p2 14 5 157 2, .p2 4 5 977 2, .p2 6 5 4397 2, .p2 12 11 1759 2, .p2 28 11 733 2, .s 2, .s 2, .s 2, .p2 5 13 5 2, .p2 4 3 677 2, .s 1, .p2 7 2 8803 23, .s 2, .p2 3 2 587 3, .s 1, .s 2,
  .p2 5 2 367 23, .p2 3 2 383 23, .s 2, .p2 3 3 89 3, .p2 20 2 2203 23, .p2 4 3 1259 2, .p2 3 3 113 3, .p2 3 2 43 41, .p2 3 5 29 2, .p2 5 2 2939 23, .s 1, .s 2, .s 1, .p1 3 2 8821, .p2 6 5 401 2, .p3 12 5 173 3 2, .s 2, .s 2, .p2 3 2 1471 3,
  .p2 13 2 1423 97, .s 2, .p2 5 2 109 3, .s 1, .p2 15 2 8831 7, .s 2, .p2 5 2 73 11, .p2 8 17 631 2, .p3 3 5 31 19 3, .s 1, .p1 5 2 8837, .s 1, .p1 3 2 8839, .s 2, .p2 27 2 421 3, .s 2, .p2 3 2 239 37, .p3 21 10 67 7 2, .s 2, .p2 5 2 4423 23,
  .p2 5 3 983 3, .s 1, .p2 8 7 8849 2, .p2 8 23 5 2, .p2 8 7 167 2, .p2 6 5 2213 2, .p2 4 5 227 2, .p2 3 2 233 19, .p2 4 3 23 2, .p2 30 22 3 2, .p2 5 2 521 23, .s 2, .p2 4 13 2953 2, .s 1, .p2 8 17 8861 2, .s 1, .p2 11 2 8863 149, .p2 4 3 277 2,
  .p2 6 3 197 3, .s 1, .p1 6 2 8867, .p2 27 2 739 3, .p2 5 2 181 7, .s 2, .p2 4 5 2957 2, .p2 7 3 1109 2, .p2 3 2 467 19, .p2 3 3 29 3, .p2 5 2 71 5, .p2 4 3 317 2, .p2 12 19 269 2, .p2 5 2 193 23, .s 2, .p3 5 13 37 5 2, .p2 3 2 107 83,
  .p2 56 31 4441 2, .s 2, .s 2, .p2 4 3 1777 2, .s 1, .s 2, .p3 5 17 101 23 2, .s 2, .s 2, .p2 3 2 523 17, .s 1, .p1 3 2 8893, .p2 5 2 4447 23, .s 2, .p2 21 11 139 2, .p3 5 2 41 31 7, .s 2, .p2 3 2 809 11, .p3 10 13 89 5 2, .p2 3 2 43 3, .s 2,
  .p2 4 3 307 2, .p2 3 3 53 7, .s 2, .p2 4 3 73 2, .p2 15 3 2969 3, .p2 12 5 131 2, .p3 20 26 151 23 2, .p2 8 13 3 2, .p3 6 11 67 7 2, .p2 9 3 557 3, .p1 3 2 2971, .p2 12 5 4457 2, .p1 3 2 1783, .p2 14 5 743 2, .s 2, .s 2, .p2 4 7 991 2,
  .p2 14 11 223 2, .p3 10 13 811 23 2, .s 1, .p2 7 2 8923 23, .s 2, .p3 7 5 23 7 5, .p2 5 2 4463 23, .p3 10 2 113 79 23, .s 1, .s 2, .p3 9 5 61 47 3, .p2 6 3 229 3, .s 1, .p1 4 2 8933, .p2 3 5 1489 3, .p2 5 2 1787 5, .p2 8 7 1117 2, .p2 15 2 331 3,
  .p3 10 11 109 41 2, .p2 3 2 1277 7, .s 1, .p2 8 17 8941 2, .p2 12 11 263 2, .p2 3 5 271 3, .s 2, .p2 6 11 1789 2, .p2 6 2 71 3, .s 2, .p2 5 2 2237 23, .p2 8 7 157 2, .s 1, .p1 5 2 8951, .s 2, .p2 12 5 1279 2, .p2 4 3 11 2, .p2 13 2 1423 199,
  .p1 3 2 2239, .p2 5 2 53 13, .s 2, .p2 6 5 17 2, .p1 8 13 2, .p2 3 2 103 29, .s 1, .p2 19 2 8963 7, .p2 6 5 3 2, .s 2, .p1 4 2 4483, .p2 24 13 7 2, .s 1, .p1 3 2 8969, .s 1, .p2 15 2 8971 7, .s 2, .s 2, .p2 8 19 641 2, .p2 4 3 359 2, .p2 6 31 3 2,
  .p2 5 2 191 47, .p1 3 2 67, .s 2, .s 2, .p2 3 2 1283 7, .p2 8 7 499 2, .p2 24 17 691 2, .s 2, .p2 7 2 599 23, .p2 6 17 4493 2, .s 2, .p3 7 5 107 7 2, .s 2, .p2 4 3 31 2, .p2 5 2 37 3, .p2 24 13 281 2, .s 2, .s 2, .p2 6 2 257 7, .p2 3 5 173 2,
  .p2 27 2 2999 3, .s 1, .p1 4 2 8999, .s 1]

def C36 : List Entry := [
  .p2 8 13 9001 2, .p2 5 2 643 7, .p2 4 5 3001 2, .p1 3 2 2251, .p2 12 13 1801 2, .s 1, .p2 7 2 9007 23, .p2 20 13 563 2, .s 2, .s 1, .p1 3 2 9011, .s 1, .p2 10 2 9013 23, .p1 4 2 4507, .p2 3 3 601 3, .p2 15 2 23 7, .p2 8 7 127 2, .p2 3 2 167 3,
  .p2 8 7 311 2, .s 2, .p2 4 5 97 2, .p2 6 5 347 2, .s 2, .s 2, .p3 11 3 149 19 5, .p2 14 5 4513 2, .s 2, .s 1, .p1 3 2 9029, .p2 3 2 43 7, .p2 3 2 821 11, .p2 27 3 1129 3, .p2 8 7 3011 2, .p2 8 7 4517 2, .s 2, .p2 6 3 251 3, .p2 5 2 1291 7,
  .p1 4 2 4519, .p2 7 2 131 23, .s 1, .p2 10 3 9041 23, .s 1, .s 2, .s 2, .s 2, .p2 18 7 4523 3, .p3 24 17 109 83 2, .s 1, .p1 6 2 9049, .s 2, .p2 16 5 431 2, .p3 15 11 73 7 2, .p3 10 19 823 23 2, .p2 10 2 503 3, .p1 3 2 1811, .p2 14 5 283 2, .s 2,
  .s 1, .p2 8 7 9059 2, .p2 6 13 151 2, .p3 5 2 41 23 17, .s 2, .p3 4 5 53 23 2, .p2 6 5 103 2, .s 2, .s 1, .p1 6 2 9067, .p2 10 13 2267 2, .p1 3 2 3023, .s 2, .p2 3 2 193 47, .p2 8 13 3 2, .p2 5 2 211 43, .p2 3 2 349 13, .p2 6 2 11 3,
  .p2 16 3 2269 2, .s 2, .p2 8 19 89 2, .p2 6 2 1297 7, .p2 3 11 227 2, .p2 5 3 1009 3, .s 2, .p1 47 2 7998061, .p2 9 3 757 3, .p2 7 2 79 23, .p3 9 5 61 59 3, .p2 6 2 233 3, .p2 3 5 71 2, .s 2, .s 1, .p1 3 2 9091, .p2 35 2 2273 23, .s 2,
  .p2 6 5 4547 2, .p2 4 6 107 2, .p2 3 5 379 2, .p2 6 5 827 2, .p2 12 5 4549 2, .p2 3 5 337 3, .s 2, .p2 4 3 479 2, .s 1, .p1 3 2 9103, .p2 3 13 569 2, .s 2, .p2 16 3 241 2, .p2 15 2 1301 7, .s 1, .p2 7 2 9109 23, .s 2, .p2 4 5 3037 2, .p2 6 5 67 2,
  .p2 48 5 701 2, .s 2, .s 2, .p2 8 13 53 2, .s 2, .s 2, .s 2, .p2 4 7 23 2, .p2 3 2 1303 7, .p2 6 5 4561 2, .p2 7 2 3041 23, .p1 3 2 2281, .s 2, .s 1, .p1 5 2 9127, .p2 4 3 163 2, .s 2, .p3 3 3 83 11 3, .p2 8 7 397 2, .s 1, .p1 5 2 9133, .s 2,
  .p3 14 11 29 7 2, .s 1, .p2 14 5 9137 2, .s 2, .p3 3 2 37 19 13, .s 2, .p2 3 2 277 3, .s 2, .s 2, .p2 9 2 127 3, .p2 3 2 59 31, .p2 3 2 269 17, .s 2, .p2 14 11 2287 2, .s 2, .s 1, .p1 3 2 9151, .s 2, .p2 16 7 241 2, .p2 10 2 199 23, .s 2, .s 1,
  .p1 5 2 9157, .p3 10 11 241 23 2, .p2 3 2 71 43, .s 1, .p1 3 2 9161, .s 2, .p2 3 2 17 7, .s 2, .p3 6 11 47 3 2, .p2 5 2 4583 23, .s 2, .p3 19 17 191 7 2, .s 2, .p2 6 17 131 2, .p2 4 5 1019 2, .s 1, .p2 8 7 9173 2, .s 2, .p2 5 2 367 5, .p2 4 3 37 2,
  .p2 12 11 23 2, .p2 8 7 353 2, .p2 8 13 137 2, .s 1, .p1 3 2 9181, .s 2, .p2 4 5 3061 2, .p2 3 11 7 2, .p3 5 2 167 23 5, .s 1, .p2 8 7 9187 2, .s 2, .s 2, .p2 3 2 919 3, .p2 3 2 101 7, .p2 24 13 383 2, .p2 5 2 317 29, .p2 6 5 4597 2, .s 2,
  .p2 6 17 11 2, .p2 6 5 541 2, .s 1, .p1 5 2 9199, .p2 8 17 5 2, .p2 5 2 3067 23, .s 1, .s 2, .s 2, .p2 16 3 263 2, .p1 4 2 4603, .p2 8 13 11 2, .s 1, .p1 5 2 9209, .p3 10 33 307 3 2, .p2 6 2 151 61, .p2 15 7 47 7, .p2 3 2 83 37, .p2 8 19 271 2,
  .p2 8 7 97 2, .p1 4 5 2, .s 2, .s 2, .p2 5 2 439 7, .s 1, .p1 3 2 9221, .p3 6 5 53 3 2, .p2 5 2 401 23, .p2 10 11 1153 2, .s 2, .s 1, .p1 5 2 9227, .p2 10 11 769 2, .s 2, .p3 6 11 71 3 2, .p2 3 2 181 3, .p2 9 2 577 3, .p2 3 2 1319 7, .p2 5 2 23 3,
  .p2 5 2 1847 5, .p1 3 2 2309, .p2 22 2 3079 149, .s 1, .s 2, .s 1, .p2 21 2 9241 7, .p2 6 5 4621 2, .p3 5 2 79 23 3, .p2 5 2 2311 23, .p2 5 2 43 5, .p2 10 2 67 23, .p2 12 17 1321 2, .s 2, .p2 10 5 3083 3, .p2 12 11 5 2]

def C37 : List Entry := [
  .p2 3 2 29 11, .p2 6 2 257 3, .s 2, .p2 4 3 661 2, .p2 5 3 617 5, .s 1, .p2 8 7 9257 2, .s 2, .p2 13 2 1423 197, .p2 14 41 463 2, .p2 4 5 7 2, .s 2, .p2 8 29 157 2, .s 2, .s 2, .p2 4 3 113 2, .p2 24 13 3089 2, .p2 12 5 331 2, .p3 6 10 31 3 2,
  .p3 21 11 103 3 2, .p2 5 2 127 73, .p2 8 13 61 2, .s 2, .p2 6 5 4637 2, .s 2, .s 1, .p2 7 2 9277 23, .p2 32 5 4639 2, .p2 7 2 1031 23, .s 1, .p2 8 13 9281 2, .s 1, .s 2, .p2 3 13 211 2, .s 2, .p2 8 7 4643 2, .p2 6 3 251 37, .s 2, .p2 18 3 1327 3,
  .p2 8 7 929 2, .p2 3 2 163 3, .s 1, .p2 19 2 9293 7, .p2 7 2 1549 23, .p2 7 2 23 13, .p3 5 11 83 7 2, .s 2, .p2 5 2 4649 23, .p2 3 2 547 17, .p2 4 11 31 2, .p3 15 2 131 71 7, .p2 14 5 4651 2, .s 2, .p2 7 3 1163 2, .p2 12 11 1861 2, .p2 6 13 3 2,
  .p2 6 2 227 41, .p2 3 5 179 2, .p2 3 2 107 29, .s 1, .p1 4 2 9311, .p2 7 11 97 2, .p2 5 2 139 67, .p1 3 2 4657, .p2 4 2 23 3, .p3 42 5 137 7 2, .p2 6 2 11 7, .s 1, .p2 24 13 9319 2, .s 2, .p2 6 2 239 3, .s 1, .s 2, .p3 7 5 37 7 2, .p3 15 2 373 7 5,
  .p1 4 2 4663, .s 2, .p2 3 5 53 2, .p2 5 2 491 23, .s 2, .p2 43 2 186149 43, .s 2, .p3 11 3 149 61 3, .p2 8 7 359 2, .s 2, .s 1, .p1 5 2 9337, .s 2, .p2 8 7 283 2, .s 1, .p2 8 7 9341 2, .s 1, .s 2, .p1 4 3 2, .p2 3 2 89 7, .p2 15 2 4673 7,
  .p2 8 17 719 2, .s 1, .p1 3 2 9349, .s 2, .p2 5 5 1039 3, .s 2, .s 2, .p2 4 7 1559 2, .p2 6 11 1871 2, .p2 5 2 2339 23, .s 2, .p2 7 2 4679 23, .s 2, .p2 3 11 3 2, .p2 5 2 37 23, .p2 12 13 151 2, .p2 5 2 3121 23, .s 2, .p2 6 19 1873 2,
  .p3 14 5 223 7 2, .p2 16 3 241 2, .p2 4 3 1171 2, .p2 6 3 347 3, .s 1, .p1 6 2 9371, .s 2, .p2 7 3 103 13, .s 2, .p1 3 2 5, .s 1, .p2 14 5 9377 2, .p2 10 2 521 3, .p2 13 2 1423 113, .p2 4 3 67 2, .p2 3 2 59 53, .p2 12 11 4691 2, .p2 3 2 853 11,
  .s 2, .s 2, .p2 4 3 19 2, .s 2, .p2 32 5 2347 2, .p2 3 2 229 41, .s 1, .p2 11 2 9391 149, .p2 9 2 587 3, .p2 3 2 101 31, .s 2, .p2 6 11 1879 2, .s 1, .s 2, .p2 4 3 127 2, .p2 13 2 1423 241, .s 2, .p3 5 2 79 23 7, .s 1, .p1 3 2 9403, .s 2, .s 2,
  .p2 9 3 4703 3, .s 2, .p2 7 5 7 2, .p2 7 2 97 23, .p2 6 11 941 2, .p2 8 7 3137 2, .s 1, .p2 27 2 9413 3, .p2 5 3 523 3, .s 2, .p2 8 7 11 2, .p1 47 2 7998061, .s 1, .p1 4 2 9419, .s 1, .p1 5 2 9421, .s 2, .p3 7 2 349 23 3, .p3 5 13 31 23 2, .s 2,
  .p1 3 2 1571, .p2 7 2 857 23, .p2 4 3 2357 2, .p2 3 2 449 7, .s 1, .p2 10 2 9431 23, .s 1, .p1 3 2 9433, .p3 10 13 89 53 2, .p3 3 2 37 17 3, .s 1, .p2 35 2 9437 23, .s 1, .p1 6 2 9439, .p2 20 11 23 2, .p2 11 2 1049 149, .s 2, .p2 4 3 71 2, .s 2,
  .p1 3 2 1889, .p1 3 2 4723, .p3 12 11 67 47 2, .s 2, .s 2, .p2 24 37 3 2, .p2 8 7 727 2, .p3 5 2 139 23 17, .p2 5 2 137 23, .p3 15 2 163 29 7, .p3 5 2 61 31 5, .p2 4 5 197 2, .p2 6 2 193 7, .p2 12 5 4729 2, .p2 4 7 1051 2, .s 1, .p1 5 2 9461, .s 1,
  .s 2, .p2 6 5 13 2, .p2 3 2 631 3, .s 1, .p1 5 2 9467, .s 2, .s 2, .s 2, .p3 4 10 41 23 2, .s 1, .p1 3 2 9473, .s 2, .p3 30 2 379 5 3, .p2 3 2 103 23, .p2 14 2 13 3, .s 1, .s 2, .p2 3 19 79 2, .p2 3 2 499 19, .s 2, .s 2, .p1 3 2 2371,
  .p2 3 2 271 7, .p2 3 2 31 3, .p2 5 2 179 53, .p2 8 7 593 2, .p2 4 13 3163 2, .s 1, .p1 3 2 9491, .p3 7 11 113 7 2, .p2 12 5 863 2, .p3 10 17 101 47 2, .p2 6 3 211 3, .s 1, .p2 14 5 9497 2, .p1 3 2 1583, .s 2, .p2 5 2 23 5]

def C38 : List Entry := [
  .p2 8 13 3167 2, .s 2, .p3 4 3 43 23 2, .s 2, .p2 7 2 1901 23, .p2 4 3 97 2, .p2 22 2 3169 149, .p2 5 2 2377 23, .p2 5 2 257 37, .s 1, .p2 10 2 9511 23, .p2 6 5 41 2, .p2 3 2 151 3, .s 2, .p3 10 2 173 23 5, .p2 16 5 241 2, .s 2, .p1 3 2 4759, .s 2,
  .s 1, .p2 10 2 9521 23, .p1 5 2 23, .p3 10 2 107 89 23, .s 2, .s 2, .p2 5 2 433 23, .p2 8 13 1361 2, .p2 10 13 397 2, .p2 6 5 733 2, .p2 3 2 953 3, .p2 15 2 353 3, .s 1, .s 2, .p2 6 3 227 3, .s 2, .p1 4 3 2, .p2 16 7 17 2, .s 1, .p1 4 2 9539, .s 2,
  .p2 3 2 47 7, .p2 5 2 367 23, .p2 8 13 3181 2, .p2 3 13 1193 2, .s 2, .s 1, .p1 6 2 9547, .s 2, .p2 4 7 1061 2, .s 1, .p2 14 5 9551 2, .s 2, .p1 37 2 3961159, .p2 24 23 281 2, .s 2, .p1 3 2 2389, .p2 5 2 503 23, .s 2, .p2 3 2 79 11,
  .p2 12 13 239 2, .p1 3 2 3187, .p2 6 5 683 2, .p2 5 2 131 73, .p2 4 7 797 2, .s 2, .p2 6 13 4783 2, .p2 16 5 1063 2, .p2 7 3 23 2, .p2 20 2 1367 23, .s 2, .p2 8 13 563 2, .p2 10 29 2393 2, .s 2, .s 2, .p2 4 3 383 2, .p2 3 2 7 3, .s 2, .p1 3 2 4789,
  .s 2, .p2 6 13 479 2, .p3 6 17 67 3 2, .p2 5 2 1597 23, .p2 5 2 37 7, .s 2, .p3 5 2 71 5 3, .s 1, .s 2, .p3 3 3 47 17 3, .s 2, .p2 3 2 137 7, .p2 6 3 139 3, .p3 7 3 109 23 2, .s 2, .s 2, .s 2, .p2 4 3 2399 2, .p2 5 2 457 7, .s 2, .p2 5 2 331 29,
  .s 1, .p2 8 7 9601 2, .s 2, .p2 8 41 11 2, .p2 18 2 7 3, .p3 6 11 113 3 2, .p2 6 2 1601 3, .p2 14 2 739 13, .p2 27 2 1201 3, .p1 3 2 3203, .p2 8 13 31 2, .p2 15 3 1373 7, .s 1, .p1 3 2 9613, .p2 8 7 11 2, .s 2, .p2 3 5 601 2, .p3 12 11 163 59 2,
  .s 1, .p2 8 7 9619 2, .p3 3 11 37 13 2, .p2 3 2 1069 3, .s 1, .p1 3 2 9623, .s 2, .s 2, .p2 5 2 4813 23, .p2 5 2 3209 23, .s 1, .p2 12 5 9629 2, .s 1, .p2 8 13 9631 2, .s 2, .p2 4 5 13 2, .p1 3 2 4817, .s 2, .p2 20 19 23 2, .s 2, .p3 5 2 79 61 23,
  .p2 3 2 7 3, .p2 8 7 241 2, .p2 5 2 311 31, .s 1, .s 2, .p1 3 2 2411, .s 2, .p3 6 17 53 7 2, .s 2, .s 1, .p1 6 2 9649, .p2 8 7 193 2, .p2 24 13 3217 2, .p2 8 13 127 2, .p2 3 3 197 7, .p1 3 2 1609, .p1 3 2 1931, .p2 3 5 71 2, .p2 13 2 1423 29,
  .p2 3 2 439 11, .p2 4 3 743 2, .s 1, .p2 21 2 9661 7, .p2 8 13 4831 2, .p1 3 2 3221, .p2 10 11 151 2, .s 2, .p3 21 11 179 3 2, .p2 10 2 1381 7, .p1 47 2 7998061, .p2 12 5 293 2, .s 2, .p2 11 2 509 149, .s 2, .s 2, .p2 3 2 691 7, .p2 3 5 43 3, .s 1,
  .p1 5 2 9677, .s 1, .p2 7 2 9679 23, .p2 8 23 11 2, .p2 4 5 461 2, .p3 7 2 103 47 23, .p2 8 13 421 2, .s 2, .p2 3 2 149 13, .p3 9 2 167 61 3, .p2 6 2 3229 3, .s 1, .p1 3 2 9689, .p3 4 7 23 19 2, .p2 3 2 881 11, .p2 5 2 2423 23, .s 2,
  .p2 3 2 131 37, .s 2, .s 1, .p2 12 11 9697 2, .s 2, .s 2, .s 2, .p2 3 2 109 89, .p2 5 2 7 3, .p2 5 2 313 31, .p2 3 11 1213 2, .p2 12 11 647 2, .p2 6 17 211 2, .p2 5 2 571 23, .p2 3 2 809 3, .p2 3 2 73 7, .p2 6 11 971 2, .p2 8 17 83 2,
  .p2 9 2 607 3, .s 2, .p2 12 5 1619 2, .s 2, .p2 4 3 347 2, .p3 6 2 79 41 3, .s 1, .p1 5 2 9719, .s 1, .p1 3 2 9721, .s 2, .s 2, .p3 18 37 61 3 2, .p2 4 3 389 2, .p2 15 2 1621 3, .p2 6 2 137 71, .p2 17 5 2383 2, .p2 15 3 23 3, .p2 8 13 139 2,
  .p2 5 2 263 37, .s 1, .p1 3 2 9733, .s 2, .s 2, .p2 6 11 1217 2, .s 2, .s 1, .p1 3 2 9739, .p2 20 11 23 2, .p3 5 2 191 23 17, .s 1, .p1 5 2 9743, .p2 4 17 29 2, .s 2, .p2 6 13 443 2, .p2 8 7 19 2, .s 1, .p1 3 2 9749, .p2 3 2 5 3]

def C39 : List Entry := [
  .p2 14 2 199 7, .p2 5 2 53 23, .p2 15 3 3251 3, .p2 8 7 4877 2, .s 2, .p3 10 11 271 3 2, .p2 12 13 887 2, .s 2, .s 2, .p2 14 11 61 2, .p2 3 2 227 43, .p2 6 5 1627 3, .p2 3 2 751 13, .p2 9 3 2441 3, .s 2, .s 1, .p2 10 2 9767 23, .s 1, .s 2,
  .p2 3 7 977 3, .p1 3 2 3257, .s 2, .p2 3 2 337 29, .p2 3 2 181 3, .p2 5 2 23 5, .p3 10 11 47 23 2, .p2 5 2 3259 23, .s 2, .p2 32 5 127 2, .s 1, .p1 5 2 9781, .s 2, .p2 7 2 1087 23, .p2 21 5 1223 2, .p3 10 3 103 23 5, .s 1, .p2 7 2 9787 23,
  .p2 12 5 2447 2, .p2 3 2 251 3, .s 1, .p1 6 2 9791, .s 2, .p2 14 11 1399 2, .s 2, .p2 3 2 653 3, .p3 10 11 79 31 2, .p3 12 31 101 97 2, .p2 5 2 71 23, .s 2, .p2 6 13 7 2, .p2 13 2 1423 11, .s 1, .s 2, .p2 4 11 43 2, .p3 5 2 53 37 5, .p1 3 2 4903,
  .s 2, .p2 5 11 613 2, .p2 3 2 577 17, .s 1, .p1 3 2 9811, .s 2, .s 2, .s 2, .p2 4 3 151 2, .s 1, .p2 15 2 9817 7, .p2 12 5 4909 2, .p2 5 2 1091 3, .p2 6 11 491 2, .p3 56 29 61 23 2, .p2 28 5 1637 2, .p3 3 2 47 19 11, .p2 8 7 307 2, .p2 8 7 131 2,
  .p2 27 5 17 3, .s 2, .s 1, .p1 37 2 3961159, .p2 3 2 983 3, .p2 3 2 113 29, .s 1, .p2 19 2 9833 7, .s 2, .p2 13 2 1423 281, .p1 3 2 2459, .p2 8 17 1093 2, .s 1, .p1 3 2 9839, .p3 7 11 41 23 2, .p2 6 19 757 2, .s 2, .p1 37 2 3961159, .p2 6 5 107 2,
  .p3 5 2 179 23 5, .p2 16 5 547 2, .s 2, .p2 3 5 1231 2, .s 2, .s 1, .p2 8 17 9851 2, .s 2, .p1 37 2 3961159, .p2 6 5 379 2, .p2 3 3 73 3, .s 1, .p2 20 3 9857 23, .s 1, .p1 5 2 9859, .s 2, .p2 3 2 173 3, .p2 16 3 4931 2, .s 2, .s 2, .p2 7 2 1973 23,
  .p2 15 3 4933 7, .p2 14 2 23 13, .p2 18 2 2467 3, .p2 4 2 139 71, .s 1, .p1 3 2 9871, .p2 5 11 617 2, .p2 8 7 1097 2, .p2 7 2 4937 23, .p3 15 3 79 7 5, .p2 41 2 14081 823, .p2 8 19 83 2, .s 2, .p2 4 7 89 2, .p3 3 11 19 13 2, .p2 4 3 241 2, .s 1,
  .p1 5 2 9883, .s 2, .p2 7 2 659 23, .s 1, .p1 6 2 9887, .s 2, .p3 12 5 31 29 2, .s 2, .p2 13 2 1423 157, .s 2, .p2 3 2 761 13, .p2 3 2 97 3, .p2 10 2 1979 5, .p2 4 3 1237 2, .p2 5 2 3299 23, .p2 16 6 241 2, .p2 24 23 521 2, .s 1, .p1 6 2 9901,
  .p2 20 2 4951 23, .s 2, .p2 9 2 619 3, .p2 3 3 283 7, .s 1, .p1 5 2 9907, .p2 11 2 2477 149, .p2 4 19 367 2, .p2 3 2 991 3, .p3 6 47 53 3 2, .p2 6 5 3 2, .p2 11 2 431 23, .p2 18 2 4957 3, .p2 6 2 661 3, .p2 8 7 67 2, .s 2, .p2 3 3 29 3,
  .p2 3 2 109 7, .s 2, .p2 4 5 3307 2, .s 1, .p1 5 2 9923, .p2 7 5 827 2, .s 2, .p2 4 3 709 2, .p2 24 13 1103 2, .s 1, .p2 8 7 9929 2, .s 1, .p2 16 3 9931 2, .s 2, .p3 12 5 43 7 2, .s 2, .p2 10 2 1987 5, .p2 3 15 3 2, .p2 5 2 523 23, .p1 3 2 4969,
  .p1 3 2 3313, .s 1, .p1 3 2 9941, .p2 24 13 1657 2, .p3 12 5 163 61 2, .s 2, .s 2, .p2 24 13 4973 2, .s 2, .s 1, .p1 3 2 9949, .s 2, .p3 15 17 107 7 3, .p2 5 13 311 2, .p2 8 17 269 2, .s 2, .s 2, .p2 4 3 131 2, .p2 15 2 3319 3, .p2 3 2 383 13,
  .s 2, .p2 20 11 23 2, .p2 5 2 1423 7, .p3 5 2 293 23 17, .p2 10 2 41 3, .s 2, .p2 12 11 1993 2, .s 1, .p1 5 2 9967, .s 2, .p2 8 7 3323 2, .p2 7 2 997 23, .p2 28 3 23 13, .s 1, .p1 3 2 9973, .p2 5 3 4987 23, .p2 16 31 241 2, .p3 10 11 43 29 2,
  .p2 6 5 907 2, .p2 5 2 1663 23, .p2 12 5 587 2, .s 2, .p2 6 2 1109 3, .p3 6 5 31 7 2, .p3 14 17 149 67 2, .p1 6 5 2, .s 2, .p1 3 2 4993, .s 2, .s 2, .s 2, .p3 5 6 37 5 3, .p2 3 2 103 97, .p2 12 31 1249 2, .p1 3 2 3331, .s 2, .p2 10 2 1999 5,
  .p2 6 11 7 2, .s 2, .p1 3 2 4999, .s 2, .p2 5 11 5 2]

theorem hC0 : ∀ n, 1 ≤ n → n < 251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 1 250 C0 (by decide +kernel)

theorem hC1 : ∀ n, 251 ≤ n → n < 501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 251 250 C1 (by decide +kernel)

theorem hC2 : ∀ n, 501 ≤ n → n < 751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 501 250 C2 (by decide +kernel)

theorem hC3 : ∀ n, 751 ≤ n → n < 1001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 751 250 C3 (by decide +kernel)

theorem hC4 : ∀ n, 1001 ≤ n → n < 1251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 1001 250 C4 (by decide +kernel)

theorem hC5 : ∀ n, 1251 ≤ n → n < 1501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 1251 250 C5 (by decide +kernel)

theorem hC6 : ∀ n, 1501 ≤ n → n < 1751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 1501 250 C6 (by decide +kernel)

theorem hC7 : ∀ n, 1751 ≤ n → n < 2001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 1751 250 C7 (by decide +kernel)

theorem hC8 : ∀ n, 2001 ≤ n → n < 2251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 2001 250 C8 (by decide +kernel)

theorem hC9 : ∀ n, 2251 ≤ n → n < 2501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 2251 250 C9 (by decide +kernel)

theorem hC10 : ∀ n, 2501 ≤ n → n < 2751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 2501 250 C10 (by decide +kernel)

theorem hC11 : ∀ n, 2751 ≤ n → n < 3001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 2751 250 C11 (by decide +kernel)

theorem hC12 : ∀ n, 3001 ≤ n → n < 3251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 3001 250 C12 (by decide +kernel)

theorem hC13 : ∀ n, 3251 ≤ n → n < 3501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 3251 250 C13 (by decide +kernel)

theorem hC14 : ∀ n, 3501 ≤ n → n < 3751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 3501 250 C14 (by decide +kernel)

theorem hC15 : ∀ n, 3751 ≤ n → n < 4001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 3751 250 C15 (by decide +kernel)

theorem hC16 : ∀ n, 4001 ≤ n → n < 4251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 4001 250 C16 (by decide +kernel)

theorem hC17 : ∀ n, 4251 ≤ n → n < 4501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 4251 250 C17 (by decide +kernel)

theorem hC18 : ∀ n, 4501 ≤ n → n < 4751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 4501 250 C18 (by decide +kernel)

theorem hC19 : ∀ n, 4751 ≤ n → n < 5001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 4751 250 C19 (by decide +kernel)

theorem hC20 : ∀ n, 5001 ≤ n → n < 5251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 5001 250 C20 (by decide +kernel)

theorem hC21 : ∀ n, 5251 ≤ n → n < 5501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 5251 250 C21 (by decide +kernel)

theorem hC22 : ∀ n, 5501 ≤ n → n < 5751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 5501 250 C22 (by decide +kernel)

theorem hC23 : ∀ n, 5751 ≤ n → n < 6001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 5751 250 C23 (by decide +kernel)

theorem hC24 : ∀ n, 6001 ≤ n → n < 6251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 6001 250 C24 (by decide +kernel)

theorem hC25 : ∀ n, 6251 ≤ n → n < 6501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 6251 250 C25 (by decide +kernel)

theorem hC26 : ∀ n, 6501 ≤ n → n < 6751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 6501 250 C26 (by decide +kernel)

theorem hC27 : ∀ n, 6751 ≤ n → n < 7001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 6751 250 C27 (by decide +kernel)

theorem hC28 : ∀ n, 7001 ≤ n → n < 7251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 7001 250 C28 (by decide +kernel)

theorem hC29 : ∀ n, 7251 ≤ n → n < 7501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 7251 250 C29 (by decide +kernel)

theorem hC30 : ∀ n, 7501 ≤ n → n < 7751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 7501 250 C30 (by decide +kernel)

theorem hC31 : ∀ n, 7751 ≤ n → n < 8001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 7751 250 C31 (by decide +kernel)

theorem hC32 : ∀ n, 8001 ≤ n → n < 8251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 8001 250 C32 (by decide +kernel)

theorem hC33 : ∀ n, 8251 ≤ n → n < 8501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 8251 250 C33 (by decide +kernel)

theorem hC34 : ∀ n, 8501 ≤ n → n < 8751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 8501 250 C34 (by decide +kernel)

theorem hC35 : ∀ n, 8751 ≤ n → n < 9001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 8751 250 C35 (by decide +kernel)

theorem hC36 : ∀ n, 9001 ≤ n → n < 9251 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 9001 250 C36 (by decide +kernel)

theorem hC37 : ∀ n, 9251 ≤ n → n < 9501 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 9251 250 C37 (by decide +kernel)

theorem hC38 : ∀ n, 9501 ≤ n → n < 9751 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 9501 250 C38 (by decide +kernel)

theorem hC39 : ∀ n, 9751 ≤ n → n < 10001 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime :=
  checkChunkLen_sound 9751 250 C39 (by decide +kernel)

end OMA.A379654R1H1

open OMA.A379654R1H1 in
theorem OMA.solution : OMA.R_oeis_a379654_R1.H1 := by
  intro n h1 h2
  by_cases h5001 : n < 5001
  · by_cases h2501 : n < 2501
    · by_cases h1251 : n < 1251
      · by_cases h501 : n < 501
        · by_cases h251 : n < 251
          · exact hC0 n (by omega) (by omega)
          · exact hC1 n (by omega) (by omega)
        · by_cases h751 : n < 751
          · exact hC2 n (by omega) (by omega)
          · by_cases h1001 : n < 1001
            · exact hC3 n (by omega) (by omega)
            · exact hC4 n (by omega) (by omega)
      · by_cases h1751 : n < 1751
        · by_cases h1501 : n < 1501
          · exact hC5 n (by omega) (by omega)
          · exact hC6 n (by omega) (by omega)
        · by_cases h2001 : n < 2001
          · exact hC7 n (by omega) (by omega)
          · by_cases h2251 : n < 2251
            · exact hC8 n (by omega) (by omega)
            · exact hC9 n (by omega) (by omega)
    · by_cases h3751 : n < 3751
      · by_cases h3001 : n < 3001
        · by_cases h2751 : n < 2751
          · exact hC10 n (by omega) (by omega)
          · exact hC11 n (by omega) (by omega)
        · by_cases h3251 : n < 3251
          · exact hC12 n (by omega) (by omega)
          · by_cases h3501 : n < 3501
            · exact hC13 n (by omega) (by omega)
            · exact hC14 n (by omega) (by omega)
      · by_cases h4251 : n < 4251
        · by_cases h4001 : n < 4001
          · exact hC15 n (by omega) (by omega)
          · exact hC16 n (by omega) (by omega)
        · by_cases h4501 : n < 4501
          · exact hC17 n (by omega) (by omega)
          · by_cases h4751 : n < 4751
            · exact hC18 n (by omega) (by omega)
            · exact hC19 n (by omega) (by omega)
  · by_cases h7501 : n < 7501
    · by_cases h6251 : n < 6251
      · by_cases h5501 : n < 5501
        · by_cases h5251 : n < 5251
          · exact hC20 n (by omega) (by omega)
          · exact hC21 n (by omega) (by omega)
        · by_cases h5751 : n < 5751
          · exact hC22 n (by omega) (by omega)
          · by_cases h6001 : n < 6001
            · exact hC23 n (by omega) (by omega)
            · exact hC24 n (by omega) (by omega)
      · by_cases h6751 : n < 6751
        · by_cases h6501 : n < 6501
          · exact hC25 n (by omega) (by omega)
          · exact hC26 n (by omega) (by omega)
        · by_cases h7001 : n < 7001
          · exact hC27 n (by omega) (by omega)
          · by_cases h7251 : n < 7251
            · exact hC28 n (by omega) (by omega)
            · exact hC29 n (by omega) (by omega)
    · by_cases h8751 : n < 8751
      · by_cases h8001 : n < 8001
        · by_cases h7751 : n < 7751
          · exact hC30 n (by omega) (by omega)
          · exact hC31 n (by omega) (by omega)
        · by_cases h8251 : n < 8251
          · exact hC32 n (by omega) (by omega)
          · by_cases h8501 : n < 8501
            · exact hC33 n (by omega) (by omega)
            · exact hC34 n (by omega) (by omega)
      · by_cases h9251 : n < 9251
        · by_cases h9001 : n < 9001
          · exact hC35 n (by omega) (by omega)
          · exact hC36 n (by omega) (by omega)
        · by_cases h9501 : n < 9501
          · exact hC37 n (by omega) (by omega)
          · by_cases h9751 : n < 9751
            · exact hC38 n (by omega) (by omega)
            · exact hC39 n (by omega) (by omega)
