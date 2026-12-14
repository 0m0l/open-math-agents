import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H2_R2

/-!
The path estimate is due to @adammcarter. We use the geometric bounds for
17-leaves from the merged reduction for the four-way split. Earlier work of
@Cameron-Lyons, @ayutaz and @jack-uf already covers the forced divisors 61,
103 and 127 in the original branch. This certificate sharpens the third
case of @jack-uf's PR 77298: absence of 271 forces both 487 and 823.

For a row (c,w,N), the table checks smaller suppliers individually. Larger
suppliers contribute at most (N+1)/(N-1). Geometric tails cover all the
terminal primes omitted from the finite products.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen B_anti one_add_le_B mersenne_bound two_pow_of_no_odd_prime
   prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1
  (zleaf_form zleaf_box_bound prod_subset_one_le close_17)
open scoped BigOperators

private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def U (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

/-- A row gives a prime, its path weight, and a cutoff for its possible suppliers. -/
private abbrev Table := List (ℕ × (ℚ × ℕ))
private def weight (t : Table) (c : ℕ) : ℚ :=
  match t.lookup c with
  | some (w, _) => w
  | none => B c

private def trial : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

private def permitted (d p : ℕ) : Bool :=
  p != d && (p + 1) % d != 0 && (p + 1) % 5 != 0 &&
  ((p + 1) % 3 != 0 || p == 11) && ((p + 1) % 7 != 0 || p == 13) &&
  ((p + 1) % 11 != 0 || p == 43) && (p + 1) % 169 != 0 &&
  (d != 127 || (((p+1)%13 != 0 || p == 103) && ((p+1)%31 != 0 || p == 61))) &&
  trial.all (fun r => p % r != 0 || p == r)

private def extraTrial : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 89, 97, 109, 113, 151, 163, 181, 191, 223, 229, 233, 263, 491, 571]
private def childPrimes : List ℕ := [19, 23, 29, 37, 43, 47, 61, 67, 71, 73, 79, 101, 103, 131, 139, 157, 163, 199, 229, 277]
private def blocked : List ℕ := [73,79,109,157,211]

private def leastChildOK (d c p : ℕ) : Bool :=
  permitted d p &&
  (p+1)%271 != 0 && ((p+1)%13 != 0 || p == 103) && ((p+1)%31 != 0 || p == 61) &&
  (p+1)%(43*43) != 0 && (p+1)%(127*127) != 0 &&
  blocked.all (fun r => (p+1)%r != 0) &&
  childPrimes.all (fun r => c ≤ r || (p+1)%r != 0) &&
  extraTrial.all (fun r => p%r != 0 || p == r)

private def rowOK (allowed : ℕ → ℕ → Bool) (t : Table) (c : ℕ) (w : ℚ) (N : ℕ) : Bool :=
  decide (U c ≤ w ∧ w ≤ B c ∧ 2 ≤ N ∧ U c * B N ≤ w) &&
  (List.range (N / c + 2)).all (fun k =>
    let p := c * k - 1
    decide (U c * weight t p ≤ w) || !allowed c p)

private def tableOK (allowed : ℕ → ℕ → Bool) (t : Table) : Bool :=
  t.all fun (c,w,N) => rowOK allowed t c w N

private lemma find_row {allowed : ℕ → ℕ → Bool} {c N : ℕ} {w : ℚ} {t : Table}
    (hc : t.lookup c = some (w,N)) (ht : tableOK allowed t = true) :
    rowOK allowed t c w N = true := by
  have mem : ∀ (u : Table), u.lookup c = some (w,N) → (c,w,N) ∈ u := by
    intro u
    induction u with
    | nil => simp
    | cons h t ih =>
      intro hc
      rcases h with ⟨a,v⟩
      by_cases eq : a = c
      · subst a
        simp [List.lookup] at hc
        subst v
        simp
      · simp [List.lookup, show (c == a) = false by simpa using Ne.symm eq] at hc
        exact List.mem_cons_of_mem _ (ih hc)
  exact List.all_eq_true.mp ht _ (mem t hc)

private lemma bounds {allowed : ℕ → ℕ → Bool} {t : Table} (ht : tableOK allowed t = true) {c : ℕ} (hc : 2 ≤ c) :
    U c ≤ weight t c ∧ weight t c ≤ B c := by
  cases h : t.lookup c with
  | none => simpa [weight, h, U, B] using one_add_le_B hc
  | some r =>
    rcases r with ⟨w,N⟩
    have hrow := find_row h ht
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
    simpa [weight, h] using And.intro hrow.1.1 hrow.1.2.1

private lemma edge {allowed : ℕ → ℕ → Bool} {c p : ℕ} {t : Table} (ht : tableOK allowed t = true)
    (hp : allowed c p = true) (hpp : 2 ≤ p) (hc : 2 ≤ c) (hd : c ∣ p+1)
    (hs : weight t c ≠ B c) : U c * weight t p ≤ weight t c := by
  cases h : t.lookup c with
  | none => simp [weight, h] at hs
  | some r =>
    rcases r with ⟨w,N⟩
    have hrow := find_row h ht
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
    rw [show weight t c = w by simp [weight, h]]
    by_cases hh : N ≤ p
    · exact (mul_le_mul_of_nonneg_left ((bounds ht hpp).2.trans (B_anti hrow.1.2.2.1 hh))
        (by dsimp [U]; positivity)).trans hrow.1.2.2.2
    · obtain ⟨k,hk⟩ := hd
      have hk' : k ≤ N / c := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using (show c*k ≤ N by omega))
      have test := List.all_eq_true.mp hrow.2 k (List.mem_range.mpr (by omega))
      have hh' : c*k-1 = p := by omega
      simpa [hh', hp] using test


private def mersenneLeaves : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}
private def mixedLeaves : Finset ℕ := {67, 271, 1087, 1114111, 17825791, 577, 2311, 2367487, 78607, 80494591, 5151653887, 2672671, 42762751, 171051007, 90870847, 5815734271, 372206993407}

-- Finite divisibility certificates cover all exponents outside the geometric tails.
private lemma small_leaf {q k j : ℕ} (hp : q.Prime) (hki : k < 21) (hji : j < 6)
    (hq : q+1=2^k*17^j) : q ∈ (if j=0 then mersenneLeaves else mixedLeaves) := by
  have cert : ∀ k : Fin 21, ∀ j : Fin 6, let x := 2^k.val*17^j.val-1
      x ∈ (if j.val=0 then mersenneLeaves else mixedLeaves) ∨ x < 2 ∨
      ∃ r ∈ ([2, 3, 7, 13, 19, 23, 41, 43, 47, 59, 67, 71, 79, 89, 101, 113, 157, 167, 179, 223, 251, 271] : List ℕ), 1 < r ∧ r < x ∧ r ∣ x := by decide
  have eq : q = 2^k*17^j-1 := by omega
  subst q
  rcases cert ⟨k,hki⟩ ⟨j,hji⟩ with h | h | ⟨r,_,hr,hlt,hdv⟩
  · exact h
  · change 2^k*17^j-1 < 2 at h
    exact False.elim (h.not_ge hp.two_le)
  · change r < 2^k*17^j-1 at hlt
    rcases (Nat.dvd_prime hp).mp hdv with h | h <;> omega

private def top (skip : ℕ → Bool) (β : ℕ → ℚ) : ℚ :=
  let w := fun q => if skip q then 1 else β q
  ((∏ q ∈ mersenneLeaves, w q) * (2097152/2097148)) *
  ((∏ q ∈ mixedLeaves, w q) * ((17825792/17825789) * (24137569/24137566)))

private theorem leaf_product {P L : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hLP : L ⊆ P)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=17)
    (β : ℕ → ℚ) (hB : ∀ q, 2 ≤ q → U q ≤ β q ∧ β q ≤ B q)
    (skip : ℕ → Bool) (noskip : ∀ q ∈ P, skip q = false) :
    ∏ q ∈ L, β q ≤ top skip β := by
  classical
  have hz : Nat.Prime 17 := by decide
  have pos : ∀ q, 2 ≤ q → 1 ≤ β q := fun q hq =>
    (show (1 : ℚ) ≤ U q by unfold U; linarith [show (0:ℚ) ≤ 1 / (q:ℚ) by positivity]).trans (hB q hq).1
  let w := fun q => if skip q then 1 else β q
  have posProd (T : Finset ℕ) (hT : T ⊆ L) : 0 ≤ ∏ q ∈ T, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (pos q (hP q (hLP (hT hq))).1.two_le)
  have small (T S : Finset ℕ) (hT : T ⊆ L) (hS : T ⊆ S) (h2 : ∀ q ∈ S, 2 ≤ q) :
      ∏ q ∈ T, β q ≤ ∏ q ∈ S, w q := by
    have eq : ∏ q ∈ T, β q = ∏ q ∈ T, w q := Finset.prod_congr rfl fun q hq => by
      simp [w,noskip q (hLP (hT hq))]
    rw [eq]
    have hpos : ∀ q ∈ S, 1 ≤ w q := fun q hq => by simp only [w]; split <;> first | exact le_rfl | exact pos q (h2 q hq)
    exact prod_subset_one_le hS (fun q hq => zero_le_one.trans (hpos q (hS hq))) hpos
  let M := L.filter (fun q => ¬ 17 ∣ q+1)
  let S := L.filter (fun q => 17 ∣ q+1)
  have hM0 : ∀ q ∈ M, ∃ k, q+1=2^k := fun q hq =>
    two_pow_of_no_odd_prime (fun c hc hc2 hdv =>
      (Finset.mem_filter.mp hq).2 (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hdv ▸ hdv))
  have hM : ∏ q ∈ M, β q ≤ (∏ q ∈ mersenneLeaves, w q) * (2097152/2097148) := by
    let MM := M.filter (fun q => q < 2097151)
    let MT := M.filter (fun q => ¬ q < 2097151)
    have sub : MM ⊆ mersenneLeaves := by
      intro q hq
      obtain ⟨hqM, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k,hk⟩ := hM0 q hqM
      have hk' : k < 21 := by
        by_contra! hh
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
        omega
      simpa using small_leaf (hP q (hLP (Finset.mem_filter.mp hqM).1)).1 hk' (by decide : 0 < 6) (by simpa using hk)
    have low := small MM mersenneLeaves ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) sub (by decide)
    have upper := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.tail_bound _ MT 2097151 rfl (by decide)
      (fun q hq => by simpa using (Finset.mem_filter.mp hq).2)
      (fun q hq r hr hlt => by
        obtain ⟨k,hk⟩ := hM0 q (Finset.mem_filter.mp hq).1
        obtain ⟨j,hj⟩ := hM0 r (Finset.mem_filter.mp hr).1
        have kj : k < j := by
          by_contra! hh
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
          omega
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) kj
        rw [pow_succ] at h
        omega)
    have upperβ : ∏ q ∈ MT, β q ≤ 2097152/2097148 := by
      refine (Finset.prod_le_prod (fun q hq => zero_le_one.trans (pos q (hP q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le))
        (fun q hq => (hB q (hP q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le).2)).trans (upper.trans ?_)
      norm_num
    rw [← Finset.prod_filter_mul_prod_filter_not M (fun q => q < 2097151) β]
    exact mul_le_mul low upperβ (posProd MT ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      ((posProd MM ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans low)
  have hf := zleaf_form hz (by decide) hP hLP hleaf
  let hi (q : ℕ) := ∃ k j : ℕ, 21 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*17^j
  let hj (q : ℕ) := ∃ k j : ℕ, 1 ≤ k ∧ 6 ≤ j ∧ q+1=2^k*17^j
  let R := S.filter (fun q => ¬ hi q)
  have boundBox (T : Finset ℕ) (hT : T ⊆ S) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
      (h : ∀ q ∈ T, ∃ i b, k ≤ i ∧ j ≤ b ∧ q+1 = 2^i*17^b) :=
    zleaf_box_bound hz (by decide) hk hj T β (fun q hq => by
      have hq2 := (hP q (hLP (Finset.mem_filter.mp (hT hq)).1)).1.two_le
      exact ⟨zero_le_one.trans (pos q hq2), (hB q hq2).2⟩) h
  have hI : ∏ q ∈ S.filter hi, β q ≤ 17825792/17825789 := by
    exact (boundBox _ (Finset.filter_subset _ _) (by decide : 1 ≤ 21) (by decide : 1 ≤ 1)
      (fun q hq => (Finset.mem_filter.mp hq).2)).trans (by norm_num)
  have hJ : ∏ q ∈ R.filter hj, β q ≤ 24137569/24137566 := by
    exact (boundBox _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      (by decide : 1 ≤ 1) (by decide : 1 ≤ 6) (fun q hq => (Finset.mem_filter.mp hq).2)).trans (by norm_num)
  have hsub : R.filter (fun q => ¬ hj q) ⊆ mixedLeaves := by
    intro q hq
    obtain ⟨hr,hjn⟩ := Finset.mem_filter.mp hq
    obtain ⟨hs,hin⟩ := Finset.mem_filter.mp hr
    obtain ⟨k,j,hk,hj',heq⟩ := hf q hs
    have hk' : k < 21 := by by_contra! hh; exact hin ⟨k,j,hh,hj',heq⟩
    have hj'' : j < 6 := by by_contra! hh; exact hjn ⟨k,j,hk,hh,heq⟩
    simpa [show j ≠ 0 by omega] using small_leaf (hP q (hLP (Finset.mem_filter.mp hs).1)).1 hk' hj'' heq
  have hsmall := small _ mixedLeaves ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) hsub (by decide)
  have hS : ∏ q ∈ S, β q ≤ (∏ q ∈ mixedLeaves, w q) * ((17825792/17825789) * (24137569/24137566)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S hi β,
      ← Finset.prod_filter_mul_prod_filter_not R hj β]
    have hR := mul_le_mul hJ hsmall (posProd _ (by
      exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))) (by norm_num)
    have hh := mul_le_mul hI hR (mul_nonneg (posProd _ (by
      exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))
      (posProd _ (by exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))) (by norm_num)
    linarith only [hh]
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 17 ∣ q+1) β, mul_comm]
  exact mul_le_mul hM hS (posProd _ (Finset.filter_subset _ _)) (le_trans (posProd _ (Finset.filter_subset _ _)) hM)

private def estimateOK (skip : ℕ → Bool) (t : Table) : Bool :=
  decide ((1+1/(2:ℚ)^32)*(1+1/(17:ℚ)^6)*top skip (weight t) < 2)

private theorem excludes {a e : ℕ} {allowed : ℕ → ℕ → Bool} {skip : ℕ → Bool} {P : Finset ℕ} {t : Table} (ht : tableOK allowed t = true)
    (num : estimateOK skip t = true) (ha : 32 ≤ a) (he : 6 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P,p)
    (nskip : ∀ q ∈ P, skip q = false)
    (admiss : ∀ p ∈ P, ∀ c ∈ P, (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({17} : Finset ℕ) → r ∣ p+1 → c ≤ r) → allowed c p = true) : False := by
  have hB := fun (p : ℕ) (hp : 2 ≤ p) => bounds ht hp
  obtain ⟨L, hLP, hleaf, main⟩ := master_gen hP (prime_dvd_prime_pow (by decide : Nat.Prime 17))
    (by positivity) E (weight t) (fun p hp => hB p (hP p hp).1.two_le)
    (fun p hp c hc hdv hmin hs => edge ht (admiss p hp c hc hmin) (hP p hp).1.two_le (hP c hc).1.two_le hdv hs)
  have cap : ∏ q ∈ L, weight t q ≤ top skip (weight t) :=
    leaf_product hP hLP (fun q hq c hc hc2 hdiv => Finset.mem_singleton.mp (hleaf q hq c hc hc2 hdiv))
      (weight t) hB skip nskip
  have hkk : ((1+17^e : ℕ) : ℚ) / ((17^e : ℕ) : ℚ) ≤ 1+1/(17:ℚ)^6 := by
    push_cast
    have hx : 0 < (17:ℚ)^e := by positivity
    have eq : (1+(17:ℚ)^e)/(17:ℚ)^e = 1+1/(17:ℚ)^e := by field_simp; ring
    rw [eq]
    exact add_le_add_right (one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) he)) _
  have hpos : 0 ≤ ∏ q ∈ L, weight t q := Finset.prod_nonneg fun p hp =>
    (show 0 ≤ U p by dsimp [U]; positivity).trans (hB p (hP p (hLP hp)).1.two_le).1
  have cap2 := main.trans (mul_le_mul (mul_le_mul_of_nonneg_left hkk (by positivity))
    cap hpos (by positivity))
  have ha' : 1 / (2:ℚ)^a ≤ 1 / (2:ℚ)^32 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add_right ha' 1) (show 0 ≤ 1+1/(17:ℚ)^6 by positivity)) (hpos.trans cap)
  exact (not_lt_of_ge (cap2.trans hs)) (of_decide_eq_true num)

private def t61 : Table := [
  (3, 416 / 279, 18),
  (7, 512 / 411, 24),
  (11, 104 / 93, 81),
  (13, 448 / 411, 166),
  (31, 512 / 495, 991),
  (43, 286 / 279, 1117),
  (67, 442 / 435, 1741),
  (103, 416 / 411, 823),
  (127, 832 / 825, 3301)]

private def t103 : Table := [
  (3, 27264640 / 18299811, 19),
  (7, 17826880 / 14466189, 27),
  (11, 6816160 / 6099937, 84),
  (13, 15598520 / 14466189, 1595),
  (31, 8192 / 7791, 109),
  (43, 18744440 / 18299811, 1967),
  (61, 7936 / 7791, 918),
  (67, 28968680 / 28522803, 2873),
  (127, 832 / 825, 3301),
  (271, 2176 / 2163, 867),
  (487, 7808 / 7791, 15583),
  (541, 2168 / 2163, 4327),
  (577, 18941060 / 18889599, 2023),
  (883, 14484340 / 14466189, 16384),
  (1087, 17826880 / 17808321, 16384),
  (1117, 426010 / 425577, 16384),
  (1153, 18908290 / 18889599, 16384),
  (1741, 28542670 / 28522803, 16384),
  (2143, 35129440 / 35108769, 16384)]

private def t127 : Table := [
  (3, 1184 / 795, 19),
  (7, 18944 / 15225, 24),
  (11, 296 / 265, 85),
  (13, 2368 / 2175, 184),
  (31, 2147500032 / 2042479393, 109),
  (43, 814 / 795, 3181),
  (61, 2080390656 / 2042479393, 939),
  (67, 285214848 / 280885153, 4152),
  (103, 15392 / 15225, 1604),
  (271, 570429696 / 567144217, 956),
  (487, 2046835968 / 2042479393, 25180),
  (541, 568332528 / 567144217, 8119),
  (577, 151520388 / 151124863, 2268),
  (823, 15244 / 15225, 60901),
  (1087, 11696 / 11685, 93481),
  (1153, 151258242 / 151124863, 131072),
  (2143, 281020512 / 280885153, 131072),
  (4327, 567283944 / 567144217, 131072),
  (15583, 2042641632 / 2042479393, 131072)]

private def t487 : Table := [
  (3, 4096 / 2751, 19),
  (7, 147968 / 118923, 24),
  (11, 1024 / 917, 86),
  (13, 18496 / 16989, 184),
  (31, 8192 / 7803, 119),
  (43, 2816 / 2751, 5503),
  (61, 7936 / 7803, 3123),
  (67, 73984 / 72861, 4165),
  (103, 120224 / 118923, 1642),
  (127, 17408 / 17271, 34543),
  (577, 73984 / 73791, 2272),
  (823, 119068 / 118923, 475693),
  (1087, 147968 / 147831, 295663),
  (1153, 73856 / 73791, 147583),
  (1951, 7808 / 7803, 15607),
  (2143, 72896 / 72861, 145723)]

private def t823 : Table := [
  (3, 278528 / 187101, 19),
  (7, 557056 / 448221, 24),
  (11, 69632 / 62367, 87),
  (13, 487424 / 448221, 206),
  (31, 1048576 / 997311, 109),
  (43, 191488 / 187101, 10693),
  (61, 1015808 / 997311, 945),
  (67, 73984 / 72861, 4165),
  (103, 452608 / 448221, 25614),
  (127, 139264 / 138171, 55270),
  (487, 999424 / 997311, 30688),
  (577, 73984 / 73791, 2272),
  (1087, 147968 / 147831, 295663),
  (1153, 73856 / 73791, 147583),
  (2143, 72896 / 72861, 145723),
  (2311, 295936 / 295695, 5235),
  (4621, 295808 / 295695, 12071),
  (5503, 187136 / 187101, 374203),
  (8191, 32768016384 / 32761983619, 32235),
  (9241, 295744 / 295695, 34789),
  (13183, 448256 / 448221, 896443),
  (15583, 997376 / 997311, 1994623),
  (16381, 32764016382 / 32761983619, 2000000),
  (18481, 295712 / 295695, 591391),
  (34543, 138176 / 138171, 276343)]

set_option maxRecDepth 15000 in
private lemma cert61 : tableOK (fun _ => permitted 61) t61 = true ∧
    estimateOK (fun p => p == 61) t61 = true := by decide +kernel
set_option maxRecDepth 15000 in
private lemma cert103 : tableOK (fun _ => permitted 103) t103 = true ∧
    estimateOK (fun p => p == 103) t103 = true := by decide +kernel
set_option maxRecDepth 15000 in
private lemma cert127 : tableOK (fun _ => permitted 127) t127 = true ∧
    estimateOK (fun p => p == 127) t127 = true := by decide +kernel
set_option maxRecDepth 15000 in
private lemma cert487 : tableOK (leastChildOK 487) t487 = true ∧
    estimateOK (fun p => p == 271) t487 = true := by decide +kernel
set_option maxRecDepth 15000 in
private lemma cert823 : tableOK (leastChildOK 823) t823 = true ∧
    estimateOK (fun p => p == 271) t823 = true := by decide +kernel
set_option maxRecDepth 12000 in
/-- The ordinary-prime balance in the 17 branch forces the following ordinary primes and supplier alternative. -/
theorem forced_divisors_of_balance {a e : ℕ} {P : Finset ℕ}
    (ha : 32 ≤ a) (he : 6 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P,p)
    (h5 : 5 ∉ P) (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h43 : 43 ∈ P) :
    61 ∈ P ∧ 103 ∈ P ∧ 127 ∈ P ∧ (271 ∈ P ∨ (487 ∈ P ∧ 823 ∈ P)) := by
  obtain ⟨close, _, unique, _, _, nosq, _, _⟩ := facts hP
    (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have own (p : ℕ) (hp : p ∈ P) (c r : ℕ) (pr : c.Prime) (hc2 : c ≠ 2) (h17 : c ≠ 17)
      (hr : r ∈ P) (hcr : c ∣ r+1) : (p+1)%c ≠ 0 ∨ p = r := by
    by_cases h : (p+1)%c=0
    · exact Or.inr (unique c pr hc2 (by simpa using h17) p hp r hr
        (Nat.dvd_of_mod_eq_zero h) hcr)
    · exact Or.inl h

  have adm {d : ℕ} (pr : d.Prime) (hd2 : d ≠ 2) (hd17 : d ≠ 17)
      (hd : d ∉ P) (prev : d = 127 → 61 ∈ P ∧ 103 ∈ P) :
      ∀ p ∈ P, permitted d p = true := by
    intro p hp
    have hdv : (p+1)%d ≠ 0 := fun h => hd
      (close d pr hd2 (by simpa using hd17) p hp (Nat.dvd_of_mod_eq_zero h))
    have h5r : (p+1)%5 ≠ 0 := fun h => h5
      (close 5 (by decide) (by decide) (by decide) p hp (Nat.dvd_of_mod_eq_zero h))
    have h13r : (p+1)%169 ≠ 0 := fun h =>
      nosq 13 (by decide) (by decide) (by decide) p hp (Nat.dvd_of_mod_eq_zero h)
    have extra : d ≠ 127 ∨ (((p+1)%13 ≠ 0 ∨ p=103) ∧ ((p+1)%31 ≠ 0 ∨ p=61)) := by
      by_cases h : d=127
      · exact Or.inr ⟨own p hp 13 103 (by decide) (by decide) (by decide) (prev h).2 (by decide),
          own p hp 31 61 (by decide) (by decide) (by decide) (prev h).1 (by decide)⟩
      · exact Or.inl h
    have trialOK : trial.all (fun r => p % r != 0 || p == r) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      have good : ∀ r ∈ trial, 1 < r := by decide
      by_cases h : p % r = 0
      · have eq := ((Nat.dvd_prime (hP p hp).1).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by have := good r hr; omega)
        simp [eq]
      · simp [h]
    have ne : p ≠ d := fun eq => hd (eq ▸ hp)
    simpa only [permitted, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] using
      And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
        ne hdv) h5r) (own p hp 3 11 (by decide) (by decide) (by decide) h11 (by decide)))
        (own p hp 7 13 (by decide) (by decide) (by decide) h13 (by decide)))
        (own p hp 11 43 (by decide) (by decide) (by decide) h43 (by decide))) h13r) extra) trialOK
  have force {d : ℕ} {t : Table} (pr : d.Prime) (hd2 : d ≠ 2) (hd17 : d ≠ 17)
      (cert : tableOK (fun _ => permitted d) t = true ∧ estimateOK (fun p => p == d) t = true)
      (prev : d = 127 → 61 ∈ P ∧ 103 ∈ P) : d ∈ P := by
    by_contra hd
    exact excludes cert.1 cert.2 ha he hP E
      (fun p hp => by simpa using (fun eq => hd (eq ▸ hp) : p ≠ d))
      (fun p hp _ _ _ => adm pr hd2 hd17 hd prev p hp)
  have m61 := force (by decide : Nat.Prime 61) (by decide) (by decide) cert61 (by intro eq; contradiction)
  have m103 := force (by decide : Nat.Prime 103) (by decide) (by decide) cert103 (by intro eq; contradiction)
  have m127 := force (by decide : Nat.Prime 127) (by decide) (by decide) cert127 (fun _ => ⟨m61,m103⟩)
  refine ⟨m61,m103,m127,?_⟩
  by_cases h271 : 271 ∈ P
  · exact Or.inl h271
  right
  have absent {r p : ℕ} (pr : r.Prime) (hr2 : r ≠ 2) (hr17 : r ≠ 17) (hr : r ∉ P) (div : r ∣ p+1) : p ∉ P :=
    fun hp => hr (close r pr hr2 (by simpa using hr17) p hp div)
  have n19 : 19 ∉ P := absent (by decide : Nat.Prime 5) (by decide) (by decide) h5 (by decide)
  have n37 : 37 ∉ P := absent (by decide : Nat.Prime 19) (by decide) (by decide) n19 (by decide)
  have n73 : 73 ∉ P := absent (by decide : Nat.Prime 37) (by decide) (by decide) n37 (by decide)
  have n79 : 79 ∉ P := absent (by decide : Nat.Prime 5) (by decide) (by decide) h5 (by decide)
  have n109 : 109 ∉ P := absent (by decide : Nat.Prime 5) (by decide) (by decide) h5 (by decide)
  have n157 : 157 ∉ P := absent (by decide : Nat.Prime 79) (by decide) (by decide) n79 (by decide)
  have n53 : 53 ∉ P := fun h => by rcases own 53 h 3 11 (by decide) (by decide) (by decide) h11 (by decide) with h | h <;> norm_num at h
  have n211 : 211 ∉ P := absent (by decide : Nat.Prime 53) (by decide) (by decide) n53 (by decide)
  have more {d : ℕ} {t : Table} (pr : d.Prime) (hd2 : d ≠ 2) (hd17 : d ≠ 17)
      (cert : tableOK (leastChildOK d) t = true ∧ estimateOK (fun p => p == 271) t = true) : d ∈ P := by
    by_contra hd
    apply excludes cert.1 cert.2 ha he hP E
      (fun p hp => by simpa using (fun eq => h271 (eq ▸ hp) : p ≠ 271))
    intro p hp c _ hmin
    have f0 := adm pr hd2 hd17 hd (fun _ => ⟨m61,m103⟩) p hp
    have f1 : (p+1)%271 ≠ 0 := fun h => absent (by decide : Nat.Prime 271) (by decide) (by decide) h271 (Nat.dvd_of_mod_eq_zero h) hp
    have f2 := own p hp 13 103 (by decide) (by decide) (by decide) m103 (by decide)
    have f3 := own p hp 31 61 (by decide) (by decide) (by decide) m61 (by decide)
    have f4 : (p+1)%(43*43) ≠ 0 := fun h => nosq 43 (by decide) (by decide) (by decide) p hp (Nat.dvd_of_mod_eq_zero h)
    have f5 : (p+1)%(127*127) ≠ 0 := fun h => nosq 127 (by decide) (by decide) (by decide) p hp (Nat.dvd_of_mod_eq_zero h)
    have f6 : blocked.all (fun r => (p+1)%r != 0) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      have typ : ∀ r ∈ blocked, Nat.Prime r ∧ r ≠ 2 ∧ r ≠ 17 := by decide
      obtain ⟨rp,r2,r17⟩ := typ r hr
      have rn : r ∉ P := by
        simp only [blocked, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
      exact bne_iff_ne.mpr (fun h => absent rp r2 r17 rn (Nat.dvd_of_mod_eq_zero h) hp)
    have f7 : childPrimes.all (fun r => c ≤ r || (p+1)%r != 0) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      have typ : ∀ r ∈ childPrimes, Nat.Prime r ∧ r ≠ 2 ∧ r ∉ ({17} : Finset ℕ) := by decide
      obtain ⟨rp,r2,r17⟩ := typ r hr
      by_cases h : (p+1)%r=0
      · simp [hmin r rp r2 r17 (Nat.dvd_of_mod_eq_zero h)]
      · simp [h]
    have f8 : extraTrial.all (fun r => p%r != 0 || p == r) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      have gt : ∀ r ∈ extraTrial, 1 < r := by decide
      by_cases h : p%r=0
      · have eq := ((Nat.dvd_prime (hP p hp).1).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by have := gt r hr; omega)
        simp [eq]
      · simp [h]
    simpa only [leastChildOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] using
      And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro f0 f1) f2) f3) f4) f5) f6) f7) f8
  exact ⟨more (by decide : Nat.Prime 487) (by decide) (by decide) cert487,
         more (by decide : Nat.Prime 823) (by decide) (by decide) cert823⟩


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H2_R2.H1 := by
  intro a e P ha he hP E h5 h11 h13 h43
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H2_R2.forced_divisors_of_balance ha he hP E h5 h11 h13 h43
