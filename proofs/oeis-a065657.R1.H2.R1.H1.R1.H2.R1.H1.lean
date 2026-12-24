import OMAReductions.R_oeis_a065657_R1_H2_R1_H1_R1_H2_R1

namespace A065657H1

open OMA.S_oeis_a065657 Finset

private def factor (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem factor_pos {p : ℕ} (hp : 2 ≤ p) : 0 < factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold factor
  exact div_pos (by linarith) (by linarith)

private theorem factor_one_lt {p : ℕ} (hp : 2 ≤ p) : 1 < factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold factor
  exact (one_lt_div (by linarith)).mpr (by linarith)

private theorem factor_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    factor q ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpqQ : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold factor
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith only [hpqQ])

private theorem golden_bounds :
    (16180339887498945 / 10000000000000000 : ℝ) < Real.goldenRatio ∧
      Real.goldenRatio < (1618033988749895 / 1000000000000000 : ℝ) := by
  have hlo : (2236067977499789 / 1000000000000000 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 5 < (2236067977499790 / 1000000000000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

private theorem digit_lift {x r : ℕ} (hx : 0 < x) (hr : 0 < r) (hcap : x < 10 ^ r) :
    ∃ t : ℕ, 10 ^ (r - 1) ≤ x * 3 ^ t ∧ x * 3 ^ t < 10 ^ r := by
  have hex : ∃ t : ℕ, 10 ^ (r - 1) ≤ x * 3 ^ t := by
    have grow (t : ℕ) : t ≤ 3 ^ t := by
      induction t with
      | zero => decide
      | succ t ih =>
        have hpos : 0 < (3 : ℕ) ^ t := by positivity
        rw [pow_succ]
        omega
    let t := 10 ^ (r - 1)
    have hmul := Nat.mul_le_mul_right (3 ^ t) (show 1 ≤ x by omega)
    rw [one_mul] at hmul
    exact ⟨t, (grow t).trans hmul⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases he : k with
  | zero => simpa [he] using hcap
  | succ j =>
    have hlt : j < Nat.find hex := by change j < k; omega
    have hj : x * 3 ^ j < 10 ^ (r - 1) := Nat.lt_of_not_ge (Nat.find_min hex hlt)
    calc
      x * 3 ^ (j + 1) = 3 * (x * 3 ^ j) := by rw [pow_succ]; ring
      _ < 3 * 10 ^ (r - 1) := Nat.mul_lt_mul_of_pos_left hj (by decide)
      _ ≤ 10 * 10 ^ (r - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ r := by
        calc
          _ = 10 ^ (r - 1 + 1) := by rw [pow_succ, Nat.mul_comm]
          _ = _ := congrArg (fun t : ℕ => 10 ^ t) (by omega)

private theorem totient_scale {x : ℕ} (h3 : 3 ∣ x) (t : ℕ) :
    (x * 3 ^ t).totient = x.totient * 3 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hd : 3 ∣ x * 3 ^ t := dvd_mul_of_dvd_left h3 _
    calc
      (x * 3 ^ (t + 1)).totient = (3 * (x * 3 ^ t)).totient := by
        congr 1; rw [pow_succ]; ring
      _ = 3 * (x * 3 ^ t).totient := Nat.totient_mul_of_prime_of_dvd (by decide) hd
      _ = x.totient * 3 ^ (t + 1) := by rw [ih, pow_succ]; ring

private theorem ratio_bounds_of_witness (x tot k r n : ℕ) (hx : 0 < x) (h3 : 3 ∣ x)
    (htot : x.totient = tot) (hkr : k ≤ r) (hkpos : 0 < k) (hcap : x < 10 ^ k)
    (hn : n ∈ M r) (lo hi : ℚ)
    (h1 : (lo : ℝ) ≤ (x : ℝ) / tot)
    (h2 : (lo : ℝ) ≤ 2 * (16180339887498945 / 10000000000000000 : ℝ) - (x : ℝ) / tot)
    (h3u : (x : ℝ) / tot ≤ hi)
    (h4u : 2 * (1618033988749895 / 1000000000000000 : ℝ) - (x : ℝ) / tot ≤ hi) :
    lo ≤ (n : ℚ) / n.totient ∧ (n : ℚ) / n.totient ≤ hi := by
  have hCapR : x < (10 : ℕ) ^ r :=
    hcap.trans_le (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hkr)
  obtain ⟨t, hLo, hHi⟩ := digit_lift hx (by omega : 0 < r) hCapR
  have hDist : OMA.S_oeis_a065657.dist (x * 3 ^ t) = |(x : ℝ) / tot - Real.goldenRatio| := by
    unfold OMA.S_oeis_a065657.dist
    rw [totient_scale h3, htot]
    push_cast
    have hmul : ((x : ℝ) * 3 ^ t) / ((tot : ℝ) * 3 ^ t) = (x : ℝ) / tot :=
      mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))
    rw [hmul]
  have hM := hn.2.2 (x * 3 ^ t) hLo hHi
  rw [hDist] at hM
  unfold OMA.S_oeis_a065657.dist at hM
  obtain ⟨hgLo, hgHi⟩ := golden_bounds
  obtain ⟨hl, hu⟩ := abs_le.mp hM
  have hR : (lo : ℝ) ≤ (n : ℝ) / n.totient ∧ (n : ℝ) / n.totient ≤ hi := by
    by_cases hsign : Real.goldenRatio ≤ (x : ℝ) / tot
    · rw [abs_of_nonneg (sub_nonneg.mpr hsign)] at hl hu
      constructor <;> linarith
    · push Not at hsign
      rw [abs_of_neg (sub_neg.mpr hsign)] at hl hu
      constructor <;> linarith
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.1
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.2

private theorem tot1 : (98845053 : ℕ).totient = 61089600 := by
  rw [show (98845053 : ℕ) = 3 * (23 * (53 * (151 * 179))) by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num)]

private theorem tot2 : (3006422763 : ℕ).totient = 1858071456 := by
  rw [show (3006422763 : ℕ) = 3 * (19 * (83 * (107 * 5939))) by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num)]

private theorem tot3 : (670941159411 : ℕ).totient = 414664440960 := by
  rw [show (670941159411 : ℕ) = 3 * (23 * (43 * (167 * (941 * 1439)))) by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]

private theorem tot4 : (6311577443001 : ℕ).totient = 3900769382400 := by
  rw [show (6311577443001 : ℕ) = 3 * (17 * (67 * (12953 * 142601))) by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num)]

private theorem tot5 : (383999695167723 : ℕ).totient = 237324863283200 := by
  rw [show (383999695167723 : ℕ) = 3 * (29 * (41 * (71 * (563 * 2693153)))) by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]

private theorem tier1_ratio {r n : ℕ} (hr : 8 ≤ r) (hn : n ∈ M r) :
    (161803392 / 100000000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ (161803406 / 100000000 : ℚ) :=
  ratio_bounds_of_witness 98845053 61089600 8 r n (by norm_num) (by norm_num) tot1 hr
    (by norm_num) (by norm_num) hn _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem tier2_ratio {r n : ℕ} (hr : 10 ≤ r) (hn : n ∈ M r) :
    (80901699267049 / 50000000000000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ (161803399215881 / 100000000000000 : ℚ) :=
  ratio_bounds_of_witness 3006422763 1858071456 10 r n (by norm_num) (by norm_num) tot2 hr
    (by norm_num) (by norm_num) hn _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem tier3_ratio {r n : ℕ} (hr : 12 ≤ r) (hn : n ∈ M r) :
    (40450849718039 / 25000000000000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ (161803398877823 / 100000000000000 : ℚ) :=
  ratio_bounds_of_witness 670941159411 414664440960 12 r n (by norm_num) (by norm_num) tot3 hr
    (by norm_num) (by norm_num) hn _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem tier4_ratio {r n : ℕ} (hr : 13 ≤ r) (hn : n ∈ M r) :
    (32360679774983 / 20000000000000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ (161803398875063 / 100000000000000 : ℚ) :=
  ratio_bounds_of_witness 6311577443001 3900769382400 13 r n (by norm_num) (by norm_num) tot4 hr
    (by norm_num) (by norm_num) hn _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem tier5_ratio {r n : ℕ} (hr : 15 ≤ r) (hn : n ∈ M r) :
    (80901699437477 / 50000000000000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ (6472135955001 / 4000000000000 : ℚ) :=
  ratio_bounds_of_witness 383999695167723 237324863283200 15 r n (by norm_num) (by norm_num) tot5
    hr (by norm_num) (by norm_num) hn _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem ratio_euler {n : ℕ} (hn : 0 < n) :
    (n : ℚ) / n.totient = ∏ p ∈ n.primeFactors, factor p := by
  have ht : (0 : ℚ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hProd : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hcast : (∏ p ∈ n.primeFactors, ((p : ℚ) - 1)) =
      (↑(∏ p ∈ n.primeFactors, (p - 1)) : ℚ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  simp only [factor, Finset.prod_div_distrib]
  rw [hcast, ← Nat.cast_prod]
  apply (div_eq_div_iff ht.ne' (by exact_mod_cast hProd.ne')).mpr
  exact_mod_cast (Nat.totient_mul_prod_primeFactors n).symm.trans (mul_comm _ _)

private theorem listed_four {l : List ℕ} (h : l.length = 4) :
    ∃ p q u v : ℕ, l = [p, q, u, v] := by
  rcases l with _ | ⟨p, l⟩; · simp at h
  rcases l with _ | ⟨q, l⟩; · simp at h
  rcases l with _ | ⟨u, l⟩; · simp at h
  rcases l with _ | ⟨v, l⟩; · simp at h
  have hnil : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
  subst l
  exact ⟨p, q, u, v, rfl⟩

private theorem sorted_four (S : Finset ℕ) (hSize : S.card = 4) :
    ∃ p q u v : ℕ, p < q ∧ q < u ∧ u < v ∧ S = {p, q, u, v} := by
  let l := S.sort (· ≤ ·)
  have hLen : l.length = 4 := by rw [Finset.length_sort, hSize]
  have hSorted : l.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨S.pairwise_sort (· ≤ ·), S.sort_nodup (· ≤ ·)⟩).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hSet : l.toFinset = S := S.sort_toFinset (· ≤ ·)
  obtain ⟨p, q, u, v, he⟩ := listed_four hLen
  rw [he] at hSorted hSet
  have h1 := List.pairwise_cons.mp hSorted
  have h2 := List.pairwise_cons.mp h1.2
  have h3 := List.pairwise_cons.mp h2.2
  exact ⟨p, q, u, v, h1.1 q (by simp), h2.1 u (by simp), h3.1 v (by simp), by simpa using hSet.symm⟩

private def isValidFactor (n : ℕ) : Bool :=
  13 ≤ n &&
  n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 &&
  !(13 < n && n % 13 == 0) && !(17 < n && n % 17 == 0) && !(19 < n && n % 19 == 0) &&
  !(23 < n && n % 23 == 0) && !(29 < n && n % 29 == 0) && !(31 < n && n % 31 == 0) &&
  !(37 < n && n % 37 == 0) && !(41 < n && n % 41 == 0) && !(43 < n && n % 43 == 0) &&
  !(47 < n && n % 47 == 0) && !(53 < n && n % 53 == 0) && !(59 < n && n % 59 == 0) &&
  !(61 < n && n % 61 == 0) && !(67 < n && n % 67 == 0) && !(71 < n && n % 71 == 0) &&
  !(73 < n && n % 73 == 0) && !(79 < n && n % 79 == 0)

private def allRange (lo len : ℕ) (f : ℕ → Bool) : Bool :=
  match len with
  | 0 => true
  | 1 => f lo
  | n + 2 =>
    let half := (n + 2) / 2
    allRange lo half f && allRange (lo + half) (n + 2 - half) f

private theorem allRange_true : ∀ len lo (f : ℕ → Bool),
    allRange lo len f = true → ∀ x, lo ≤ x → x < lo + len → f x = true := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro lo f h x hxLo hxHi
    match len with
    | 0 => omega
    | 1 =>
      have hx : x = lo := by omega
      subst hx
      simpa [allRange] using h
    | n + 2 =>
      simp only [allRange, Bool.and_eq_true] at h
      let half := (n + 2) / 2
      have hHalfLt : half < n + 2 := by omega
      have hRemLt : n + 2 - half < n + 2 := by omega
      by_cases hSide : x < lo + half
      · exact ih half hHalfLt lo f h.1 x hxLo hSide
      · exact ih (n + 2 - half) hRemLt (lo + half) f h.2 x (by omega) (by omega)

private def tierOK (minProd maxProd loN loD hiN hiD P3 Q3 u : ℕ) : Bool :=
  if maxProd != 0 && maxProd ≤ P3 * (u + 1) then true
  else if hiN * Q3 ≤ hiD * P3 then true
  else if loN * Q3 ≤ loD * P3 then false
  else
    let vLo := max (u + 1) (max ((minProd + P3 - 1) / P3) ((hiN * Q3) / (hiN * Q3 - hiD * P3)))
    let vHiRat := (loN * Q3) / (loN * Q3 - loD * P3)
    let vHi := if maxProd == 0 then vHiRat else min ((maxProd - 1) / P3) vHiRat
    if vHi < vLo then true
    else
      allRange vLo (vHi + 1 - vLo) fun v =>
        !(isValidFactor v &&
          loN * Q3 * (v - 1) ≤ loD * P3 * v &&
          hiD * P3 * v ≤ hiN * Q3 * (v - 1))

private def tripleOK (p q u : ℕ) : Bool :=
  let P3 := 35 * p * q * u
  let Q3 := 24 * (p - 1) * (q - 1) * (u - 1)
  tierOK 0 1000000000 161803392 100000000 161803406 100000000 P3 Q3 u &&
  tierOK 1000000000 100000000000 80901699267049 50000000000000 161803399215881 100000000000000 P3 Q3 u &&
  tierOK 100000000000 1000000000000 40450849718039 25000000000000 161803398877823 100000000000000 P3 Q3 u &&
  tierOK 1000000000000 100000000000000 32360679774983 20000000000000 161803398875063 100000000000000 P3 Q3 u &&
  tierOK 100000000000000 0 80901699437477 50000000000000 6472135955001 4000000000000 P3 Q3 u

private def pairOK (p q : ℕ) : Bool :=
  if !(p < q && isValidFactor p && isValidFactor q) then true
  else
    let P2 := 35 * p * q
    let Q2 := 24 * (p - 1) * (q - 1)
    if !(161803406 * Q2 > 100000000 * P2) then true
    else if !(161803392 * Q2 * (q - 1) ^ 2 ≤ 100000000 * P2 * q ^ 2) then true
    else
      let uLo := max (q + 1) ((161803406 * Q2) / (161803406 * Q2 - 100000000 * P2))
      if 5820 ≤ uLo then false
      else
        (161803392 * Q2 * 5819 ^ 2 > 100000000 * P2 * 5820 ^ 2) &&
        allRange uLo (5820 - uLo) fun u =>
          if 161803392 * Q2 * (u - 1) ^ 2 > 100000000 * P2 * u ^ 2 then true
          else if !isValidFactor u then true
          else tripleOK p q u

private def pOK (p : ℕ) : Bool :=
  allRange (p + 1) 128 fun q => pairOK p q

private theorem chk13 : pOK 13 = true := by decide +kernel
private theorem chk17 : pOK 17 = true := by decide +kernel
private theorem chk19 : pOK 19 = true := by decide +kernel
private theorem chk23 : pOK 23 = true := by decide +kernel
private theorem chk29 : pOK 29 = true := by decide +kernel
private theorem chk31 : pOK 31 = true := by decide +kernel
private theorem chk37 : pOK 37 = true := by decide +kernel

private theorem isValidFactor_of_prime {x : ℕ} (hp : x.Prime) (hx13 : 13 ≤ x) :
    isValidFactor x = true := by
  have ndvd (d : ℕ) (hd1 : 1 < d) (hdx : d < x) : ¬ d ∣ x := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega
  have hmod (d : ℕ) (hd1 : 1 < d) (hdx : d < x) : x % d ≠ 0 :=
    fun h => ndvd d hd1 hdx (Nat.dvd_of_mod_eq_zero h)
  have hc (d : ℕ) (hd1 : 1 < d) : ((!(decide (d < x) && (x % d == 0))) = true) := by
    by_cases hdx : d < x
    · simp [hdx, hmod d hd1 hdx]
    · simp [hdx]
  unfold isValidFactor
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simpa using hx13,
    by simpa using hmod 2 (by decide) (by omega)⟩,
    by simpa using hmod 3 (by decide) (by omega)⟩,
    by simpa using hmod 5 (by decide) (by omega)⟩,
    by simpa using hmod 7 (by decide) (by omega)⟩,
    by simpa using hmod 11 (by decide) (by omega)⟩,
    hc 13 (by decide)⟩, hc 17 (by decide)⟩, hc 19 (by decide)⟩, hc 23 (by decide)⟩,
    hc 29 (by decide)⟩, hc 31 (by decide)⟩, hc 37 (by decide)⟩, hc 41 (by decide)⟩,
    hc 43 (by decide)⟩, hc 47 (by decide)⟩, hc 53 (by decide)⟩, hc 59 (by decide)⟩,
    hc 61 (by decide)⟩, hc 67 (by decide)⟩, hc 71 (by decide)⟩, hc 73 (by decide)⟩,
    hc 79 (by decide)⟩

private theorem div_le_of_mul_ge {A B v : ℕ} (hA : 0 < A) (h : B ≤ A * v) : B / A ≤ v := by
  by_contra! hv
  have h1 : A * v < A * (B / A) := Nat.mul_lt_mul_of_pos_left hv hA
  have h2 : A * (B / A) ≤ B := Nat.mul_div_le B A
  omega

private theorem ceil_div_le_of_le_mul {a b v : ℕ} (hb : 0 < b) (h : a ≤ b * v) :
    (a + b - 1) / b ≤ v :=
  (Nat.div_le_iff_le_mul_add_pred hb).mpr (by omega)

private theorem lt_add_sub_of_le {a b v : ℕ} (_ha : a ≤ v) (hb : v ≤ b) :
    v < a + (b + 1 - a) := by omega

private theorem tierOK_false {minProd maxProd loN loD hiN hiD P3 Q3 u v : ℕ}
    (hOK : tierOK minProd maxProd loN loD hiN hiD P3 Q3 u = true)
    (hP3 : 0 < P3) (hQ3 : 0 < Q3) (hloD : 0 < loD) (hhiD : 0 < hiD)
    (huv : u + 1 ≤ v) (hv2 : 2 ≤ v) (hv : isValidFactor v = true)
    (hMin : minProd ≤ P3 * v) (hMax : maxProd = 0 ∨ P3 * v < maxProd)
    (hLo : (loN : ℚ) / loD ≤ (P3 * v : ℚ) / (Q3 * (v - 1)))
    (hHi : (P3 * v : ℚ) / (Q3 * (v - 1)) ≤ (hiN : ℚ) / hiD) : False := by
  have hv1 : 1 ≤ v := by omega
  have hQ3posQ : (0 : ℚ) < Q3 := by exact_mod_cast hQ3
  have hvSubPos : (0 : ℚ) < (v : ℚ) - 1 := by
    have : (2 : ℚ) ≤ v := by exact_mod_cast hv2
    linarith
  have hLoN : loN * Q3 * (v - 1) ≤ loD * P3 * v := by
    have hD1 : (0 : ℚ) < loD := by exact_mod_cast hloD
    have hD2 : (0 : ℚ) < Q3 * ((v : ℚ) - 1) := mul_pos hQ3posQ hvSubPos
    have hm := (div_le_div_iff₀ hD1 hD2).mp hLo
    have hcast : ((loN * Q3 * (v - 1) : ℕ) : ℚ) ≤ (loD * P3 * v : ℕ) := by
      simp only [Nat.cast_mul, Nat.cast_sub hv1, Nat.cast_one]
      linarith
    exact_mod_cast hcast
  have hHiN : hiD * P3 * v ≤ hiN * Q3 * (v - 1) := by
    have hD1 : (0 : ℚ) < Q3 * ((v : ℚ) - 1) := mul_pos hQ3posQ hvSubPos
    have hD2 : (0 : ℚ) < hiD := by exact_mod_cast hhiD
    have hm := (div_le_div_iff₀ hD1 hD2).mp hHi
    have hcast : ((hiD * P3 * v : ℕ) : ℚ) ≤ (hiN * Q3 * (v - 1) : ℕ) := by
      simp only [Nat.cast_mul, Nat.cast_sub hv1, Nat.cast_one]
      linarith
    exact_mod_cast hcast
  have hMaxNot : (maxProd != 0 && maxProd ≤ P3 * (u + 1)) = false := by
    rcases hMax with rfl | hlt
    · simp
    · have hle : P3 * (u + 1) ≤ P3 * v := Nat.mul_le_mul_left P3 huv
      have hfalse : ¬ maxProd ≤ P3 * (u + 1) := by omega
      simp [hfalse]
  have hHiGt : hiD * P3 < hiN * Q3 := by
    by_contra! hle
    have h1 : hiN * Q3 * (v - 1) ≤ hiD * P3 * (v - 1) := Nat.mul_le_mul_right _ hle
    have hPos : 0 < hiD * P3 := Nat.mul_pos hhiD hP3
    have hEqSub : hiD * P3 * (v - 1) = hiD * P3 * v - hiD * P3 := by
      rw [Nat.mul_sub, mul_one]
    have hge : hiD * P3 ≤ hiD * P3 * v := Nat.le_mul_of_pos_right _ hv1
    omega
  unfold tierOK at hOK
  rw [if_neg (by simp [hMaxNot])] at hOK
  rw [if_neg (by omega)] at hOK
  by_cases hLoCmp : loN * Q3 ≤ loD * P3
  · rw [if_pos hLoCmp] at hOK; contradiction
  rw [if_neg hLoCmp] at hOK
  have hLoGt : loD * P3 < loN * Q3 := by omega
  have hvLo1 : (minProd + P3 - 1) / P3 ≤ v := ceil_div_le_of_le_mul hP3 hMin
  have hvLo2 : (hiN * Q3) / (hiN * Q3 - hiD * P3) ≤ v := by
    apply div_le_of_mul_ge (by omega)
    rw [Nat.sub_mul]
    rw [Nat.mul_sub, mul_one] at hHiN
    have hle0 : hiN * Q3 ≤ hiN * Q3 * v := Nat.le_mul_of_pos_right _ hv1
    have hle1 : hiD * P3 * v ≤ hiN * Q3 * v := Nat.mul_le_mul_right v hHiGt.le
    omega
  have hvLo : max (u + 1) (max ((minProd + P3 - 1) / P3) ((hiN * Q3) / (hiN * Q3 - hiD * P3))) ≤ v :=
    max_le huv (max_le hvLo1 hvLo2)
  have hvHiRat : v ≤ (loN * Q3) / (loN * Q3 - loD * P3) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [mul_comm v _, Nat.sub_mul]
    rw [Nat.mul_sub, mul_one] at hLoN
    have hle2 : loD * P3 * v ≤ loN * Q3 * v := Nat.mul_le_mul_right v hLoGt.le
    omega
  have hvHi : v ≤ if maxProd == 0 then (loN * Q3) / (loN * Q3 - loD * P3)
      else min ((maxProd - 1) / P3) ((loN * Q3) / (loN * Q3 - loD * P3)) := by
    rcases hMax with rfl | hlt
    · simpa using hvHiRat
    · have hne : (maxProd == 0) = false := beq_false_of_ne (by omega)
      rw [if_neg (by simp [hne])]
      exact le_min ((Nat.le_div_iff_mul_le hP3).mpr (by rw [mul_comm]; omega)) hvHiRat
  let a := max (u + 1) (max ((minProd + P3 - 1) / P3) ((hiN * Q3) / (hiN * Q3 - hiD * P3)))
  let b := if maxProd == 0 then (loN * Q3) / (loN * Q3 - loD * P3)
    else min ((maxProd - 1) / P3) ((loN * Q3) / (loN * Q3 - loD * P3))
  have ha : a ≤ v := hvLo
  have hb : v ≤ b := hvHi
  have hNotLt : ¬ b < a := by omega
  change (if b < a then true else allRange a (b + 1 - a) _) = true at hOK
  rw [if_neg hNotLt] at hOK
  have hvIn : v < a + (b + 1 - a) := lt_add_sub_of_le ha hb
  have hAll := allRange_true (b + 1 - a) a _ hOK v ha hvIn
  simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
    decide_eq_false_iff_not, hv, Bool.true_and] at hAll
  rcases hAll with hBad1 | hBad2
  · exact hBad1 hLoN
  · exact hBad2 hHiN

private theorem triple_tier_false {r n p q u v : ℕ} (hr8 : 8 ≤ r) (hn : n ∈ M r)
    (hp : 13 ≤ p) (hq : p < q) (hu : q < u) (hv : u < v)
    (hvValid : isValidFactor v = true)
    (hRad : 35 * p * q * u * v ≤ n)
    (hRatio : (n : ℚ) / n.totient = (35 / 24 : ℚ) * factor p * factor q * factor u * factor v)
    (hTriple : tripleOK p q u = true) : False := by
  have hnLt : n < 10 ^ r := hn.2.1
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  have huPos : 0 < u := by omega
  have hpSub : 0 < p - 1 := by omega
  have hqSub : 0 < q - 1 := by omega
  have huSub : 0 < u - 1 := by omega
  have hP3 : 0 < 35 * p * q * u := by positivity
  have hQ3 : 0 < 24 * (p - 1) * (q - 1) * (u - 1) := by positivity
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1))
  have hq1 : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  have hu1 : (u : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : u ≠ 1))
  have hv1 : (v : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : v ≠ 1))
  have hEq : (n : ℚ) / n.totient =
      ((35 * p * q * u : ℕ) * (v : ℚ)) / ((24 * (p - 1) * (q - 1) * (u - 1) : ℕ) * ((v : ℚ) - 1)) := by
    rw [hRatio]
    unfold factor
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one, Nat.cast_ofNat]
    field_simp [hp1, hq1, hu1, hv1]
  unfold tripleOK at hTriple
  simp only [Bool.and_eq_true] at hTriple
  obtain ⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩, ht5⟩ := hTriple
  set P3 := 35 * p * q * u
  set Q3 := 24 * (p - 1) * (q - 1) * (u - 1)
  by_cases c1 : P3 * v < 1000000000
  · obtain ⟨hl, hh⟩ := tier1_ratio hr8 hn
    rw [hEq] at hl hh
    exact tierOK_false ht1 hP3 hQ3 (by decide) (by decide) (by omega) (by omega) hvValid
      (Nat.zero_le _) (Or.inr c1) (by simpa [P3, Q3] using hl) (by simpa [P3, Q3] using hh)
  by_cases c2 : P3 * v < 100000000000
  · have hr10 : 10 ≤ r := by
      by_contra! hr
      have hPow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ 9 by omega)
      norm_num at hPow
      omega
    obtain ⟨hl, hh⟩ := tier2_ratio hr10 hn
    rw [hEq] at hl hh
    exact tierOK_false ht2 hP3 hQ3 (by norm_num) (by norm_num) (by omega) (by omega) hvValid
      (by omega) (Or.inr c2) (by simpa [P3, Q3] using hl) (by simpa [P3, Q3] using hh)
  by_cases c3 : P3 * v < 1000000000000
  · have hr12 : 12 ≤ r := by
      by_contra! hr
      have hPow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ 11 by omega)
      norm_num at hPow
      omega
    obtain ⟨hl, hh⟩ := tier3_ratio hr12 hn
    rw [hEq] at hl hh
    exact tierOK_false ht3 hP3 hQ3 (by norm_num) (by norm_num) (by omega) (by omega) hvValid
      (by omega) (Or.inr c3) (by simpa [P3, Q3] using hl) (by simpa [P3, Q3] using hh)
  by_cases c4 : P3 * v < 100000000000000
  · have hr13 : 13 ≤ r := by
      by_contra! hr
      have hPow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ 12 by omega)
      norm_num at hPow
      omega
    obtain ⟨hl, hh⟩ := tier4_ratio hr13 hn
    rw [hEq] at hl hh
    exact tierOK_false ht4 hP3 hQ3 (by norm_num) (by norm_num) (by omega) (by omega) hvValid
      (by omega) (Or.inr c4) (by simpa [P3, Q3] using hl) (by simpa [P3, Q3] using hh)
  · have hr15 : 15 ≤ r := by
      by_contra! hr
      have hPow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ 14 by omega)
      norm_num at hPow
      omega
    obtain ⟨hl, hh⟩ := tier5_ratio hr15 hn
    rw [hEq] at hl hh
    exact tierOK_false ht5 hP3 hQ3 (by norm_num) (by norm_num) (by omega) (by omega) hvValid
      (by omega) (Or.inl rfl) (by simpa [P3, Q3] using hl) (by simpa [P3, Q3] using hh)

private theorem pairOK_false {r n p q u v : ℕ} (hr8 : 8 ≤ r) (hn : n ∈ M r)
    (hp : 13 ≤ p) (hq : p < q) (hu : q < u) (hv : u < v)
    (hpV : isValidFactor p = true) (hqV : isValidFactor q = true)
    (huV : isValidFactor u = true) (hvV : isValidFactor v = true)
    (hRad : 35 * p * q * u * v ≤ n)
    (hRatio : (n : ℚ) / n.totient = (35 / 24 : ℚ) * factor p * factor q * factor u * factor v)
    (hPair : pairOK p q = true) : False := by
  obtain ⟨hl1, hh1⟩ := tier1_ratio hr8 hn
  rw [hRatio] at hl1 hh1
  have hp2 : 2 ≤ p := by omega
  have hq2 : 2 ≤ q := by omega
  have hu2 : 2 ≤ u := by omega
  have hv2 : 2 ≤ v := by omega
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1))
  have hq1 : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  have hu1 : (u : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : u ≠ 1))
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  have huPos : 0 < u := by omega
  have hpSub : 0 < p - 1 := by omega
  have hqSub : 0 < q - 1 := by omega
  have huSub : 0 < u - 1 := by omega
  have hP2Pos : 0 < 35 * p * q := by positivity
  have hQ2Pos : 0 < 24 * (p - 1) * (q - 1) := by positivity
  have hT2Pos : (0 : ℚ) < (35 / 24 : ℚ) * factor p * factor q :=
    mul_pos (mul_pos (by norm_num) (factor_pos hp2)) (factor_pos hq2)
  have hUpper2 : (35 / 24 : ℚ) * factor p * factor q * factor u ≤ 161803406 / 100000000 := by
    have hv1 := (factor_one_lt hv2).le
    have hle : (35 / 24 : ℚ) * factor p * factor q * factor u ≤
        (35 / 24 : ℚ) * factor p * factor q * factor u * factor v := by
      calc _ = ((35 / 24 : ℚ) * factor p * factor q * factor u) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hv1 (mul_pos hT2Pos (factor_pos hu2)).le
    exact hle.trans hh1
  have hT2Lt : (35 / 24 : ℚ) * factor p * factor q < 161803406 / 100000000 := by
    have hu1lt := factor_one_lt hu2
    calc (35 / 24 : ℚ) * factor p * factor q
        = ((35 / 24 : ℚ) * factor p * factor q) * 1 := (mul_one _).symm
      _ < ((35 / 24 : ℚ) * factor p * factor q) * factor u := mul_lt_mul_of_pos_left hu1lt hT2Pos
      _ ≤ 161803406 / 100000000 := hUpper2
  have hCond1 : 100000000 * (35 * p * q) < 161803406 * (24 * (p - 1) * (q - 1)) := by
    have hT2Q : ((35 * p * q : ℕ) : ℚ) / ((24 * (p - 1) * (q - 1) : ℕ) : ℚ) <
        161803406 / 100000000 := by
      convert hT2Lt using 1
      unfold factor
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q),
        Nat.cast_one, Nat.cast_ofNat]
      field_simp [hp1, hq1]
    have hD1 : (0 : ℚ) < (24 * (p - 1) * (q - 1) : ℕ) := by exact_mod_cast hQ2Pos
    have hm := (div_lt_div_iff₀ hD1 (by norm_num)).mp hT2Q
    have hcast : ((100000000 * (35 * p * q) : ℕ) : ℚ) <
        (161803406 * (24 * (p - 1) * (q - 1)) : ℕ) := by
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_ofNat] at hm ⊢
      linarith
    exact_mod_cast hcast
  have hLower2 : (161803392 / 100000000 : ℚ) ≤
      (35 / 24 : ℚ) * factor p * factor q * factor q ^ 2 := by
    have hfu : factor u ≤ factor q := factor_antitone hq2 hu.le
    have hfv : factor v ≤ factor q := factor_antitone hq2 (hu.trans hv).le
    have hm := mul_le_mul hfu hfv (factor_pos hv2).le (factor_pos hq2).le
    calc (161803392 / 100000000 : ℚ)
        ≤ (35 / 24 : ℚ) * factor p * factor q * factor u * factor v := hl1
      _ = ((35 / 24 : ℚ) * factor p * factor q) * (factor u * factor v) := by ring
      _ ≤ ((35 / 24 : ℚ) * factor p * factor q) * (factor q * factor q) :=
        mul_le_mul_of_nonneg_left hm hT2Pos.le
      _ = _ := by ring
  have hCond2 : 161803392 * (24 * (p - 1) * (q - 1)) * (q - 1) ^ 2 ≤
      100000000 * (35 * p * q) * q ^ 2 := by
    have hQ : (161803392 : ℚ) / 100000000 ≤
        ((35 * p * q * q ^ 2 : ℕ) : ℚ) / ((24 * (p - 1) * (q - 1) * (q - 1) ^ 2 : ℕ) : ℚ) := by
      convert hLower2 using 1
      unfold factor
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_ofNat]
      field_simp [hp1, hq1]
      all_goals norm_num
    have hD2 : (0 : ℚ) < (24 * (p - 1) * (q - 1) * (q - 1) ^ 2 : ℕ) := by
      exact_mod_cast (by positivity : 0 < 24 * (p - 1) * (q - 1) * (q - 1) ^ 2)
    have hm := (div_le_div_iff₀ (by norm_num) hD2).mp hQ
    have hcast : ((161803392 * (24 * (p - 1) * (q - 1)) * (q - 1) ^ 2 : ℕ) : ℚ) ≤
        (100000000 * (35 * p * q) * q ^ 2 : ℕ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_ofNat] at hm ⊢
      linarith
    exact_mod_cast hcast
  unfold pairOK at hPair
  rw [if_neg (by simp [hq, hpV, hqV])] at hPair
  rw [if_neg (by simp [hCond1])] at hPair
  rw [if_neg (by simp [hCond2])] at hPair
  set P2 := 35 * p * q
  set Q2 := 24 * (p - 1) * (q - 1)
  set uLo := max (q + 1) ((161803406 * Q2) / (161803406 * Q2 - 100000000 * P2))
  by_cases hBigLo : 5820 ≤ uLo
  · rw [if_pos hBigLo] at hPair; contradiction
  rw [if_neg hBigLo] at hPair
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPair
  obtain ⟨hSmall5820, hAllU⟩ := hPair
  have huLo : uLo ≤ u := by
    apply max_le hu
    apply div_le_of_mul_ge (by omega)
    have hUpperN : 100000000 * P2 * u ≤ 161803406 * Q2 * (u - 1) := by
      have hQ : ((35 * p * q * u : ℕ) : ℚ) / ((24 * (p - 1) * (q - 1) * (u - 1) : ℕ) : ℚ) ≤
          161803406 / 100000000 := by
        convert hUpper2 using 1
        unfold factor
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
          Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ u),
          Nat.cast_one, Nat.cast_ofNat]
        field_simp [hp1, hq1, hu1]
      have hD2 : (0 : ℚ) < (24 * (p - 1) * (q - 1) * (u - 1) : ℕ) := by
        exact_mod_cast (by positivity : 0 < 24 * (p - 1) * (q - 1) * (u - 1))
      have hm := (div_le_div_iff₀ hD2 (by norm_num)).mp hQ
      have hcast : ((100000000 * P2 * u : ℕ) : ℚ) ≤ (161803406 * Q2 * (u - 1) : ℕ) := by
        dsimp [P2, Q2]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
          Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ u),
          Nat.cast_one, Nat.cast_ofNat] at hm ⊢
        linarith
      exact_mod_cast hcast
    rw [Nat.sub_mul]
    rw [Nat.mul_sub, mul_one] at hUpperN
    have hle0 : 161803406 * Q2 ≤ 161803406 * Q2 * u :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hle1 : 100000000 * P2 * u ≤ 161803406 * Q2 * u :=
      Nat.mul_le_mul_right u hCond1.le
    omega
  have huSq : 161803392 * Q2 * (u - 1) ^ 2 ≤ 100000000 * P2 * u ^ 2 := by
    have hLowU : (161803392 / 100000000 : ℚ) ≤
        (35 / 24 : ℚ) * factor p * factor q * factor u ^ 2 := by
      have hfv : factor v ≤ factor u := factor_antitone hu2 hv.le
      calc (161803392 / 100000000 : ℚ)
          ≤ (35 / 24 : ℚ) * factor p * factor q * factor u * factor v := hl1
        _ ≤ (35 / 24 : ℚ) * factor p * factor q * factor u * factor u :=
          mul_le_mul_of_nonneg_left hfv (mul_pos hT2Pos (factor_pos hu2)).le
        _ = _ := by ring
    have hQ : (161803392 : ℚ) / 100000000 ≤
        ((P2 * u ^ 2 : ℕ) : ℚ) / ((Q2 * (u - 1) ^ 2 : ℕ) : ℚ) := by
      convert hLowU using 1
      unfold factor P2 Q2
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ u),
        Nat.cast_one, Nat.cast_ofNat]
      field_simp [hp1, hq1, hu1]
    have hD2 : (0 : ℚ) < (Q2 * (u - 1) ^ 2 : ℕ) := by
      exact_mod_cast (by positivity : 0 < Q2 * (u - 1) ^ 2)
    have hm := (div_le_div_iff₀ (by norm_num) hD2).mp hQ
    have hcast : ((161803392 * Q2 * (u - 1) ^ 2 : ℕ) : ℚ) ≤ (100000000 * P2 * u ^ 2 : ℕ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ u),
        Nat.cast_one, Nat.cast_ofNat] at hm ⊢
      linarith
    exact_mod_cast hcast
  have huLt5820 : u < 5820 := by
    by_contra! h5820
    have hfu : factor u ≤ factor 5820 := factor_antitone (by decide) h5820
    have hfv : factor v ≤ factor 5820 := factor_antitone (by decide) (h5820.trans hv.le)
    have hLow5820 : (161803392 / 100000000 : ℚ) ≤
        (35 / 24 : ℚ) * factor p * factor q * factor 5820 ^ 2 := by
      have hm := mul_le_mul hfu hfv (factor_pos hv2).le (factor_pos (by decide)).le
      calc (161803392 / 100000000 : ℚ)
          ≤ (35 / 24 : ℚ) * factor p * factor q * factor u * factor v := hl1
        _ = ((35 / 24 : ℚ) * factor p * factor q) * (factor u * factor v) := by ring
        _ ≤ ((35 / 24 : ℚ) * factor p * factor q) * (factor 5820 * factor 5820) :=
          mul_le_mul_of_nonneg_left hm hT2Pos.le
        _ = _ := by ring
    have hQ : (161803392 : ℚ) / 100000000 ≤
        ((P2 * 5820 ^ 2 : ℕ) : ℚ) / ((Q2 * 5819 ^ 2 : ℕ) : ℚ) := by
      convert hLow5820 using 1
      unfold factor P2 Q2
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_ofNat]
      field_simp [hp1, hq1]
      all_goals norm_num
    have hD2 : (0 : ℚ) < (Q2 * 5819 ^ 2 : ℕ) := by
      exact_mod_cast (by positivity : 0 < Q2 * 5819 ^ 2)
    have hm := (div_le_div_iff₀ (by norm_num) hD2).mp hQ
    have hNat : 161803392 * Q2 * 5819 ^ 2 ≤ 100000000 * P2 * 5820 ^ 2 := by
      have hQ2c : ((161803392 * Q2 * 5819 ^ 2 : ℕ) : ℚ) ≤ (100000000 * P2 * 5820 ^ 2 : ℕ) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hm ⊢
        linarith
      exact_mod_cast hQ2c
    omega
  have hStep := allRange_true (5820 - uLo) uLo _ hAllU u huLo (by omega)
  rw [if_neg (by simp [huSq])] at hStep
  rw [if_neg (by simp [huV])] at hStep
  exact triple_tier_false hr8 hn hp hq hu hv hvV hRad hRatio hStep

end A065657H1

theorem OMA.solution : OMA.R_oeis_a065657_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro r hr8 n hn h2 hCard h5 h7 h11 hBig
  by_contra h3
  have hnPos : 0 < n := by omega
  let base : Finset ℕ := {5, 7}
  have hBase : base ⊆ n.primeFactors := by
    intro w hw
    simp only [base, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (by decide : Nat.Prime 5).mem_primeFactors h5 hnPos.ne'
    · exact (by decide : Nat.Prime 7).mem_primeFactors h7 hnPos.ne'
  let rest := n.primeFactors \ base
  have hRestCard : rest.card = 4 := by
    dsimp [rest]
    rw [Finset.card_sdiff_of_subset hBase, show base.card = 2 by decide, hCard]
  obtain ⟨p, q, u, v, hpq, hqu, huv, hRestEq⟩ := A065657H1.sorted_four rest hRestCard
  have hMem : ∀ w ∈ ({p, q, u, v} : Finset ℕ),
      w.Prime ∧ 13 ≤ w ∧ A065657H1.isValidFactor w = true := by
    intro w hw
    have hwR : w ∈ rest := hRestEq ▸ hw
    obtain ⟨hm, hout⟩ := Finset.mem_sdiff.mp hwR
    have hwp := Nat.prime_of_mem_primeFactors hm
    have hwd := Nat.dvd_of_mem_primeFactors hm
    have hw13 : 13 ≤ w := by
      by_contra! hlt
      have hSmall : ∀ i : Fin 13, i.val.Prime →
          i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 := by decide
      rcases hSmall ⟨w, hlt⟩ hwp with rfl | rfl | hw5 | hw7 | rfl
      · exact h2 hwd
      · exact h3 hwd
      · exact hout (by simp [base, show w = 5 from hw5])
      · exact hout (by simp [base, show w = 7 from hw7])
      · exact h11 hwd
    exact ⟨hwp, hw13, A065657H1.isValidFactor_of_prime hwp hw13⟩
  obtain ⟨hpP, hp13, hpV⟩ := hMem p (by simp)
  obtain ⟨hqP, _, hqV⟩ := hMem q (by simp)
  obtain ⟨huP, _, huV⟩ := hMem u (by simp)
  obtain ⟨hvP, _, hvV⟩ := hMem v (by simp)
  have hBaseProdN : (∏ w ∈ base, w) = 35 := by
    dsimp [base]; rw [Finset.prod_pair (by decide : (5 : ℕ) ≠ 7)]; norm_num
  have hRestProdN : (∏ w ∈ rest, w) = p * q * u * v := by
    rw [hRestEq,
      Finset.prod_insert (by simp [hpq.ne, (hpq.trans hqu).ne, (hpq.trans (hqu.trans huv)).ne]),
      Finset.prod_insert (by simp [hqu.ne, (hqu.trans huv).ne]),
      Finset.prod_pair huv.ne]
    ring
  have hRad : 35 * p * q * u * v ≤ n := by
    have hPf : (∏ w ∈ n.primeFactors, w) = 35 * p * q * u * v := by
      rw [← Finset.prod_sdiff hBase, show n.primeFactors \ base = rest from rfl,
        hRestProdN, hBaseProdN]
      ring
    rw [← hPf]
    exact Nat.le_of_dvd hnPos (Nat.prod_primeFactors_dvd n)
  have hRatio : (n : ℚ) / n.totient =
      (35 / 24 : ℚ) * A065657H1.factor p * A065657H1.factor q *
        A065657H1.factor u * A065657H1.factor v := by
    have hBaseFactor : A065657H1.factor 5 * A065657H1.factor 7 = (35 / 24 : ℚ) := by
      norm_num [A065657H1.factor]
    have hBaseProdF : (∏ w ∈ base, A065657H1.factor w) = (35 / 24 : ℚ) := by
      dsimp [base]; rw [Finset.prod_pair (by decide : (5 : ℕ) ≠ 7)]; exact hBaseFactor
    have hRestProdF : (∏ w ∈ rest, A065657H1.factor w) =
        A065657H1.factor p * A065657H1.factor q * A065657H1.factor u * A065657H1.factor v := by
      rw [hRestEq,
        Finset.prod_insert (by simp [hpq.ne, (hpq.trans hqu).ne, (hpq.trans (hqu.trans huv)).ne]),
        Finset.prod_insert (by simp [hqu.ne, (hqu.trans huv).ne]),
        Finset.prod_pair huv.ne]
      ring
    rw [A065657H1.ratio_euler hnPos, ← Finset.prod_sdiff hBase,
      show n.primeFactors \ base = rest from rfl, hRestProdF, hBaseProdF]
    ring
  obtain ⟨hl1, _⟩ := A065657H1.tier1_ratio hr8 hn
  rw [hRatio] at hl1
  have hp2 : 2 ≤ p := by omega
  have hq2 : 2 ≤ q := by omega
  have hu2 : 2 ≤ u := by omega
  have hv2 : 2 ≤ v := by omega
  have hpLt41 : p < 41 := by
    by_contra! hp41
    have h1 := A065657H1.factor_antitone (by decide : 2 ≤ 41) hp41
    have h2' := A065657H1.factor_antitone (by decide : 2 ≤ 41) (hp41.trans hpq.le)
    have h3' := A065657H1.factor_antitone (by decide : 2 ≤ 41) (hp41.trans (hpq.le.trans hqu.le))
    have h4 := A065657H1.factor_antitone (by decide : 2 ≤ 41)
      (hp41.trans (hpq.le.trans (hqu.le.trans huv.le)))
    have hpos41 : (0 : ℚ) ≤ A065657H1.factor 41 := (A065657H1.factor_pos (by decide)).le
    have hp_le := mul_le_mul h1 h2' (A065657H1.factor_pos hq2).le hpos41
    have huv_le := mul_le_mul h3' h4 (A065657H1.factor_pos hv2).le hpos41
    have hquad := mul_le_mul hp_le huv_le
      (mul_pos (A065657H1.factor_pos hu2) (A065657H1.factor_pos hv2)).le
      (mul_nonneg hpos41 hpos41)
    have hle : (35 / 24 : ℚ) * A065657H1.factor p * A065657H1.factor q *
        A065657H1.factor u * A065657H1.factor v ≤ (35 / 24 : ℚ) * A065657H1.factor 41 ^ 4 := by
      have hscale := mul_le_mul_of_nonneg_left hquad (by norm_num : (0 : ℚ) ≤ 35 / 24)
      have heq1 : (35 / 24 : ℚ) * A065657H1.factor 41 ^ 4 =
          35 / 24 * (A065657H1.factor 41 * A065657H1.factor 41 *
            (A065657H1.factor 41 * A065657H1.factor 41)) := by ring
      have heq2 : (35 / 24 : ℚ) * A065657H1.factor p * A065657H1.factor q *
          A065657H1.factor u * A065657H1.factor v =
          35 / 24 * (A065657H1.factor p * A065657H1.factor q *
            (A065657H1.factor u * A065657H1.factor v)) := by ring
      linarith [hscale, heq1, heq2]
    have hnum : (35 / 24 : ℚ) * A065657H1.factor 41 ^ 4 < 161803392 / 100000000 := by
      norm_num [A065657H1.factor]
    linarith
  have hqLt131 : q < 131 := by
    by_contra! hq131
    have h1 := A065657H1.factor_antitone (by decide : 2 ≤ 13) hp13
    have h2' := A065657H1.factor_antitone (by decide : 2 ≤ 131) hq131
    have h3' := A065657H1.factor_antitone (by decide : 2 ≤ 131) (hq131.trans hqu.le)
    have h4 := A065657H1.factor_antitone (by decide : 2 ≤ 131) (hq131.trans (hqu.le.trans huv.le))
    have hpos13 : (0 : ℚ) ≤ A065657H1.factor 13 := (A065657H1.factor_pos (by decide)).le
    have hpos131 : (0 : ℚ) ≤ A065657H1.factor 131 := (A065657H1.factor_pos (by decide)).le
    have hpq_le := mul_le_mul h1 h2' (A065657H1.factor_pos hq2).le hpos13
    have huv_le := mul_le_mul h3' h4 (A065657H1.factor_pos hv2).le hpos131
    have hquad := mul_le_mul hpq_le huv_le
      (mul_pos (A065657H1.factor_pos hu2) (A065657H1.factor_pos hv2)).le
      (mul_nonneg hpos13 hpos131)
    have hle : (35 / 24 : ℚ) * A065657H1.factor p * A065657H1.factor q *
        A065657H1.factor u * A065657H1.factor v ≤
        (35 / 24 : ℚ) * A065657H1.factor 13 * A065657H1.factor 131 ^ 3 := by
      have hscale := mul_le_mul_of_nonneg_left hquad (by norm_num : (0 : ℚ) ≤ 35 / 24)
      have heq1 : (35 / 24 : ℚ) * A065657H1.factor 13 * A065657H1.factor 131 ^ 3 =
          35 / 24 * (A065657H1.factor 13 * A065657H1.factor 131 *
            (A065657H1.factor 131 * A065657H1.factor 131)) := by ring
      have heq2 : (35 / 24 : ℚ) * A065657H1.factor p * A065657H1.factor q *
          A065657H1.factor u * A065657H1.factor v =
          35 / 24 * (A065657H1.factor p * A065657H1.factor q *
            (A065657H1.factor u * A065657H1.factor v)) := by ring
      linarith [hscale, heq1, heq2]
    have hnum : (35 / 24 : ℚ) * A065657H1.factor 13 * A065657H1.factor 131 ^ 3 <
        161803392 / 100000000 := by
      norm_num [A065657H1.factor]
    linarith
  have hpCases : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 := by
    have hSmall : ∀ i : Fin 41, 13 ≤ i.val → i.val.Prime →
        i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨
        i.val = 29 ∨ i.val = 31 ∨ i.val = 37 := by decide
    exact hSmall ⟨p, hpLt41⟩ hp13 hpP
  have hpOK : A065657H1.pOK p = true := by
    rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact A065657H1.chk13
    · exact A065657H1.chk17
    · exact A065657H1.chk19
    · exact A065657H1.chk23
    · exact A065657H1.chk29
    · exact A065657H1.chk31
    · exact A065657H1.chk37
  have hPair : A065657H1.pairOK p q = true :=
    A065657H1.allRange_true 128 (p + 1) _ hpOK q (by omega) (by omega)
  exact A065657H1.pairOK_false hr8 hn hp13 hpq hqu huv hpV hqV huV hvV hRad hRatio hPair
