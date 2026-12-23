import OMAStatements.S_mo_430385

open OMA.S_mo_430385

-- ============================================================================
-- Section 0: Core Nat.sqrt Lemmas & Structural Binary-Search Square Root
-- ============================================================================

private theorem nat_le_sqrt_of_sq_le {a n : Nat} (h : a * a ≤ n) : a ≤ Nat.sqrt n := by
  by_cases hlt : Nat.sqrt n < a
  · have h1 : Nat.sqrt n + 1 ≤ a := hlt
    have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    have h3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    omega
  · omega

private theorem nat_sq_le_of_le_sqrt {a n : Nat} (h : a ≤ Nat.sqrt n) : a * a ≤ n :=
  Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le n)

private theorem nat_sqrt_le_of_lt_sq {n m : Nat} (h : n < (m + 1) * (m + 1)) : Nat.sqrt n ≤ m := by
  by_cases hgt : m + 1 ≤ Nat.sqrt n
  · have h1 : (m + 1) * (m + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hgt hgt
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    omega
  · omega

private theorem nat_sqrt_mono {a b : Nat} (h : a ≤ b) : Nat.sqrt a ≤ Nat.sqrt b :=
  nat_le_sqrt_of_sq_le (Nat.le_trans (Nat.sqrt_le a) h)

private theorem nat_sqrt_eq_of_bounds {n s : Nat}
    (h1 : s * s ≤ n) (h2 : n < (s + 1) * (s + 1)) : Nat.sqrt n = s :=
  Nat.le_antisymm (nat_sqrt_le_of_lt_sq h2) (nat_le_sqrt_of_sq_le h1)

private def isqrtBin (n lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    let mid := (lo + hi + 1) / 2
    if mid * mid ≤ n then isqrtBin n mid hi fuel
    else isqrtBin n lo (mid - 1) fuel

private theorem isqrtBin_spec (n : Nat) :
    ∀ (fuel lo hi : Nat),
      lo ≤ hi → hi - lo < 2 ^ fuel →
      lo * lo ≤ n → n < (hi + 1) * (hi + 1) →
      let r := isqrtBin n lo hi fuel
      r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hgap hlo hhi
    have : lo = hi := by omega
    subst this
    exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hle hgap hlo hhi
    unfold isqrtBin
    dsimp only
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hmid : ((lo + hi + 1) / 2) * ((lo + hi + 1) / 2) ≤ n
    · rw [if_pos hmid]
      exact ih ((lo + hi + 1) / 2) hi (by omega) (by omega) hmid hhi
    · rw [if_neg hmid]
      have hlt : n < ((lo + hi + 1) / 2) * ((lo + hi + 1) / 2) := by omega
      have hmid_pos : 1 ≤ (lo + hi + 1) / 2 := by
        by_cases h0 : (lo + hi + 1) / 2 = 0
        · rw [h0] at hlt; omega
        · omega
      have hlo_lt_mid : lo < (lo + hi + 1) / 2 := by
        by_cases hge : (lo + hi + 1) / 2 ≤ lo
        · have : ((lo + hi + 1) / 2) * ((lo + hi + 1) / 2) ≤ lo * lo := Nat.mul_le_mul hge hge
          omega
        · omega
      have hsucc : ((lo + hi + 1) / 2 - 1) + 1 = (lo + hi + 1) / 2 := by omega
      exact ih lo ((lo + hi + 1) / 2 - 1) (by omega) (by omega) hlo (by rw [hsucc]; exact hlt)

private def isqrtFast (n : Nat) : Nat := isqrtBin n 0 1023 10

private theorem isqrtFast_eq_sqrt (n : Nat) (hn : n < 1048576) : isqrtFast n = Nat.sqrt n := by
  have hspec := isqrtBin_spec n 10 0 1023 (by omega) (by decide) (by omega) (by omega)
  exact (nat_sqrt_eq_of_bounds hspec.1 hspec.2).symm

private def classNumberFast (D : Nat) : Nat :=
  let maxA := isqrtFast (D / 3)
  ((List.range maxA).map (fun i => reducedCountForA D (i + 1))).foldl (· + ·) 0

private theorem classNumberFast_eq (D : Nat) (hD : D < 3000000) :
    classNumberFast D = classNumber D := by
  unfold classNumberFast classNumber
  rw [isqrtFast_eq_sqrt (D / 3) (by omega)]

private def fixedPointsWpFast (p : Nat) : Nat :=
  if p ≤ 3 then 2
  else if p % 4 = 1 then classNumberFast (4 * p)
  else classNumberFast (4 * p) + classNumberFast p

private theorem fixedPointsWpFast_eq (p : Nat) (hp : p < 500000) :
    fixedPointsWpFast p = fixedPointsWp p := by
  unfold fixedPointsWpFast fixedPointsWp
  by_cases h3 : p ≤ 3
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3]
    by_cases h4 : p % 4 = 1
    · rw [if_pos h4, if_pos h4, classNumberFast_eq (4 * p) (by omega)]
    · rw [if_neg h4, if_neg h4, classNumberFast_eq (4 * p) (by omega), classNumberFast_eq p (by omega)]

private def genusX0PlusFast (p : Nat) : Nat :=
  if p ≤ 3 then 0
  else (2 * genusX0 p + 2 - fixedPointsWpFast p) / 4

private theorem genusX0PlusFast_eq (p : Nat) (hp : p < 500000) :
    genusX0PlusFast p = genusX0Plus p := by
  unfold genusX0PlusFast genusX0Plus
  by_cases h3 : p ≤ 3
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3, fixedPointsWpFast_eq p hp]


-- ============================================================================
-- Section 1: Part 1 — \Gamma_0(p) Group Structure & Atkin-Lehner Normalizer
-- ============================================================================

private theorem part1_gamma0_atkin_lehner :
    ∀ (p : Nat),
      InGamma0 p matId ∧
      (∀ M N : Mat2, InGamma0 p M → InGamma0 p N → InGamma0 p (matMul M N)) ∧
      (∀ M : Mat2, InGamma0 p M → InGamma0 p (matAdj M) ∧ matMul M (matAdj M) = matId) ∧
      matMul (atkinLehner p) (atkinLehner p) = matSmul (-(p : Int)) matId ∧
      (∀ M : Mat2, InGamma0 p M →
        ∃ M' : Mat2, InGamma0 p M' ∧
          matMul (matMul (atkinLehner p) M) (matAdj (atkinLehner p)) = matSmul (p : Int) M') := by
  intro p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, ⟨0, by unfold matId; simp⟩⟩
  · rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨hdet1, hc1⟩ ⟨hdet2, hc2⟩
    unfold InGamma0 matMul matDet at *
    dsimp only at *
    refine ⟨?_, ?_⟩
    · have hmul : (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) -
                  (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2) =
                  (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2) := by
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
        have h1 : a1 * (a2 * (c1 * b2)) = a1 * (b2 * (c1 * a2)) := by
          rw [Int.mul_left_comm a2 c1 b2, Int.mul_comm a2 b2, Int.mul_left_comm c1 b2 a2]
        have h2 : a1 * (a2 * (d1 * d2)) = a1 * (d1 * (a2 * d2)) := by
          rw [Int.mul_left_comm a2 d1 d2]
        have h3 : b1 * (c2 * (c1 * b2)) = b1 * (c1 * (b2 * c2)) := by
          rw [Int.mul_left_comm c2 c1 b2, Int.mul_comm c2 b2]
        have h4 : b1 * (c2 * (d1 * d2)) = b1 * (d2 * (d1 * c2)) := by
          rw [Int.mul_left_comm c2 d1 d2, Int.mul_comm c2 d2, Int.mul_left_comm d1 d2 c2]
        have h5 : a1 * (b2 * (d1 * c2)) = a1 * (d1 * (b2 * c2)) := by
          rw [Int.mul_left_comm b2 d1 c2]
        have h6 : b1 * (d2 * (c1 * a2)) = b1 * (c1 * (a2 * d2)) := by
          rw [Int.mul_left_comm d2 c1 a2, Int.mul_comm d2 a2]
        rw [h1, h2, h3, h4, h5, h6]
        omega
      rw [hmul, hdet1, hdet2]; rfl
    · rcases hc1 with ⟨k1, hk1⟩
      rcases hc2 with ⟨k2, hk2⟩
      refine ⟨k1 * a2 + d1 * k2, ?_⟩
      rw [hk1, hk2]
      simp only [Int.mul_add, Int.mul_assoc]
      rw [Int.mul_left_comm d1 (p : Int) k2]
  · rintro ⟨a, b, c, d⟩ ⟨hdet, hc⟩
    unfold InGamma0 matAdj matMul matDet matId at *
    dsimp only at *
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Int.mul_comm d a, Int.neg_mul_neg]; exact hdet
    · rcases hc with ⟨k, hk⟩
      exact ⟨-k, by rw [hk, Int.mul_neg]⟩
    · congr 1
      · rw [Int.mul_neg, Int.sub_eq_add_neg] at *; omega
      · rw [Int.mul_neg, Int.mul_comm b a]; omega
      · rw [Int.mul_neg, Int.mul_comm d c]; omega
      · rw [Int.mul_neg, Int.mul_comm c b, Int.mul_comm d a]; omega
  · unfold matMul atkinLehner matSmul matId
    dsimp only
    congr 1 <;> omega
  · rintro ⟨a, b, c, d⟩ ⟨hdet, ⟨k, hk⟩⟩
    refine ⟨⟨d, -k, -(p : Int) * b, a⟩, ?_, ?_⟩
    · unfold InGamma0 matDet at *
      dsimp only at *
      refine ⟨?_, ⟨-b, by rw [Int.neg_mul, Int.mul_neg]⟩⟩
      rw [Int.mul_comm d a, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have h1 : k * ((p : Int) * b) = b * ((p : Int) * k) := by
        rw [Int.mul_left_comm k (p : Int) b, Int.mul_comm k b, Int.mul_left_comm b (p : Int) k]
      rw [h1, ← hk]; exact hdet
    · unfold matMul atkinLehner matAdj matSmul
      dsimp only at hk ⊢
      rw [hk]
      congr 1 <;> simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero,
        Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul, Int.mul_one, Int.mul_assoc]
      · rw [Int.mul_comm d (p : Int)]
      · rw [Int.mul_comm b (p : Int)]

-- ============================================================================
-- Section 2: Decidable Primality & Basic Prime Divisibility Lemmas
-- ============================================================================

private def hasDivisorFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if d * d > n then false
    else if n % d = 0 then true
    else hasDivisorFrom n (d + 1) fuel'

private def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else !hasDivisorFrom n 2 n

private theorem hasDivisorFrom_true_iff (n : Nat) :
    ∀ (d fuel : Nat), d ≥ 2 → hasDivisorFrom n d fuel = true →
      ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  intro d fuel
  induction fuel generalizing d with
  | zero => intro _ h; cases h
  | succ fuel' ih =>
    intro hd h
    unfold hasDivisorFrom at h
    split at h
    · cases h
    · split at h
      · rename_i hle hmod
        exact ⟨d, Nat.le_refl d, Nat.le_of_not_lt hle, Nat.dvd_of_mod_eq_zero hmod⟩
      · rcases ih (d + 1) (by omega) h with ⟨k, hk1, hk2, hk3⟩
        exact ⟨k, by omega, hk2, hk3⟩

private theorem hasDivisorFrom_false_no_dvd (n : Nat) :
    ∀ (d fuel : Nat), d ≥ 2 → n < d + fuel → hasDivisorFrom n d fuel = false →
      ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  intro d fuel
  induction fuel generalizing d with
  | zero =>
    intro hd hlt _ k hk1 hk2
    have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
    have : d ≤ d * d := Nat.le_mul_self d
    omega
  | succ fuel' ih =>
    intro hd hlt h k hk1 hk2 hdvd
    unfold hasDivisorFrom at h
    split at h
    · rename_i hgt
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · split at h
      · cases h
      · rename_i _ hne
        by_cases hkd : k = d
        · subst hkd
          exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) (by omega) (by omega) h k (by omega) hk2 hdvd

private theorem isPrime_of_bool (p : Nat) (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  split at h
  · cases h
  · rename_i hge
    have hp2 : 2 ≤ p := by omega
    have hfalse : hasDivisorFrom p 2 p = false := by
      cases hc : hasDivisorFrom p 2 p
      · rfl
      · rw [hc] at h; cases h
    refine ⟨hp2, ?_⟩
    intro d hdvd
    by_cases hd0 : d = 0
    · subst hd0; rcases hdvd with ⟨k, hk⟩; omega
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    by_cases hdp : d = p
    · exact Or.inr hdp
    have hd2 : 2 ≤ d := by omega
    rcases hdvd with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      by_cases hq0 : q = 0
      · subst hq0; omega
      by_cases hq1 : q = 1
      · subst hq1; omega
      omega
    by_cases hle : d ≤ q
    · have hsq : d * d ≤ p := by rw [hq]; exact Nat.mul_le_mul_left d hle
      exact False.elim (hasDivisorFrom_false_no_dvd p 2 p (by omega) (by omega) hfalse d hd2 hsq ⟨q, hq⟩)
    · have hqle : q ≤ d := by omega
      have hsq : q * q ≤ p := by rw [hq]; exact Nat.mul_le_mul_right q hqle
      exact False.elim (hasDivisorFrom_false_no_dvd p 2 p (by omega) (by omega) hfalse q hq2 hsq
        ⟨d, by rw [Nat.mul_comm]; exact hq⟩)

private theorem isPrimeBool_of_isPrime (p : Nat) (hp : IsPrime p) : isPrimeBool p = true := by
  unfold isPrimeBool
  have hnotlt : ¬ (p < 2) := by have := hp.1; omega
  rw [if_neg hnotlt]
  cases hc : hasDivisorFrom p 2 p
  · rfl
  · rcases hasDivisorFrom_true_iff p 2 p (by omega) hc with ⟨k, hk2, hksq, hkdvd⟩
    rcases hp.2 k hkdvd with h1 | h2
    · omega
    · subst h2
      have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
      omega

private theorem isPrime_not_dvd_of_lt {p d : Nat} (hp : IsPrime p) (hd1 : 1 < d) (hdp : d < p) :
    ¬ (d ∣ p) := by
  intro hdvd
  rcases hp.2 d hdvd with h1 | h2 <;> omega

private theorem isPrime_gcd_eq_one_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hdvd with h1 | h2
  · exact h1
  · exfalso; apply hnd; rw [← h2]; exact Nat.gcd_dvd_right p a

private theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ham : a % p = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ham)
  · right
    have ha : ¬ (p ∣ a) := fun h => ham (Nat.mod_eq_zero_of_dvd h)
    have hcop : Nat.Coprime p a := isPrime_gcd_eq_one_of_not_dvd hp ha
    exact hcop.dvd_of_dvd_mul_left h

private theorem isPrime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    have : p ∣ 1 := h
    have := Nat.le_of_dvd (by omega) this
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

-- ============================================================================
-- Section 3: Part 2 & Part 3 — Riemann-Hurwitz & Reduced Binary Quadratic Forms
-- ============================================================================

private theorem part2_riemann_hurwitz :
    (∀ p : Nat, IsPrime p → 5 ≤ p →
        12 * genusX0 p + 3 * nu2 p + 4 * nu3 p = p + 1) ∧
    (∀ p : Nat, IsPrime p → 5 ≤ p → p ≤ 131 →
        4 * genusX0Plus p + fixedPointsWp p = 2 * genusX0 p + 2) := by
  refine ⟨?_, ?_⟩
  · intro p hp hp5
    have hnd2 : ¬ (2 ∣ p) := isPrime_not_dvd_of_lt hp (by omega) (by omega)
    have hnd3 : ¬ (3 ∣ p) := isPrime_not_dvd_of_lt hp (by omega) (by omega)
    have hmod2 : p % 2 = 1 := by
      have : p % 2 ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
      omega
    have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
      omega
    unfold genusX0 nu2 nu3
    have hnotle : ¬ (p ≤ 3) := by omega
    rw [if_neg hnotle]
    by_cases h4 : p % 4 = 1 <;> by_cases h3 : p % 3 = 1 <;>
      simp only [h4, h3, ite_true, ite_false] <;> omega
  · have hchk : (List.range 132).all (fun p =>
        if isPrimeBool p && decide (5 ≤ p) then
          decide (4 * genusX0PlusFast p + fixedPointsWpFast p = 2 * genusX0 p + 2)
        else true) = true := by
      decide
    intro p hp hp5 hp131
    have hmem : p ∈ List.range 132 := List.mem_range.mpr (by omega)
    have hall := List.all_eq_true.mp hchk p hmem
    have hpb : isPrimeBool p = true := isPrimeBool_of_isPrime p hp
    have h5b : decide (5 ≤ p) = true := decide_eq_true hp5
    rw [hpb, h5b] at hall
    have heq := of_decide_eq_true hall
    rw [genusX0PlusFast_eq p (by omega), fixedPointsWpFast_eq p (by omega)] at heq
    exact heq

private theorem part3_reduced_forms :
    ∀ (D a : Nat) (b : Int) (c : Nat),
      IsReducedForm D a b c →
        1 ≤ a ∧ a ≤ Nat.sqrt (D / 3) ∧ isReducedPairBool D a b = true := by
  intro D a b c ⟨ha0, hdisc, hblt, hble, hac, hsym, hgcd⟩
  have ha1 : 1 ≤ a := ha0
  have hbb : b * b ≤ (a : Int) * (a : Int) := by
    by_cases hb0 : 0 ≤ b
    · exact Int.mul_le_mul hble hble hb0 (by omega)
    · have hnb : -b ≤ (a : Int) := by omega
      have hnb0 : 0 ≤ -b := by omega
      have hsq : (-b) * (-b) ≤ (a : Int) * (a : Int) := Int.mul_le_mul hnb hnb hnb0 (by omega)
      rw [Int.neg_mul_neg] at hsq
      exact hsq
  have h4aa : 4 * (a : Int) * (a : Int) ≤ 4 * (a : Int) * (c : Int) := by
    have hacI : (a : Int) ≤ (c : Int) := Int.ofNat_le.mpr hac
    have h4a0 : 0 ≤ 4 * (a : Int) := by omega
    exact Int.mul_le_mul_of_nonneg_left hacI h4a0
  have h3aaI : 3 * ((a : Int) * (a : Int)) ≤ (D : Int) := by
    rw [Int.mul_assoc, Int.mul_assoc] at h4aa
    rw [Int.mul_assoc] at hdisc
    omega
  have h3aa : 3 * (a * a) ≤ D := by
    have hcast : ((3 * (a * a) : Nat) : Int) = 3 * ((a : Int) * (a : Int)) := by
      simp only [Int.natCast_mul]; rfl
    omega
  have haasq : a * a ≤ D / 3 := by omega
  have hasqrt : a ≤ Nat.sqrt (D / 3) := nat_le_sqrt_of_sq_le haasq
  refine ⟨ha1, hasqrt, ?_⟩
  unfold isReducedPairBool
  have hane0 : a ≠ 0 := by omega
  rw [if_neg hane0]
  dsimp only
  have hmod : (b * b + (D : Int)) % (4 * (a : Int)) = 0 := by
    rw [hdisc]
    exact Int.mul_emod_right (4 * (a : Int)) (c : Int)
  rw [if_neg (by omega)]
  have hdiv : (b * b + (D : Int)) / (4 * (a : Int)) = (c : Int) := by
    rw [hdisc]
    exact Int.mul_ediv_cancel_left (c : Int) (by omega)
  have htoNat : ((b * b + (D : Int)) / (4 * (a : Int))).toNat = c := by
    rw [hdiv]; rfl
  rw [htoNat]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hblt, hble⟩, hac⟩, ?_⟩, hgcd⟩
  by_cases hEq : a = c
  · exact Or.inr (hsym hEq)
  · exact Or.inl hEq

-- ============================================================================
-- Section 4: List Counting, Foldl Sums, and Quadratic Congruence Bounds
-- ============================================================================

private def listSumNat (l : List Nat) : Nat :=
  l.foldl (· + ·) 0

private theorem foldl_add_init (l : List Nat) (acc : Nat) :
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + x), ih x]
    omega

private theorem listSumNat_cons (x : Nat) (xs : List Nat) :
    listSumNat (x :: xs) = x + listSumNat xs := by
  unfold listSumNat
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_init xs x

private theorem listSumNat_append (l1 l2 : List Nat) :
    listSumNat (l1 ++ l2) = listSumNat l1 + listSumNat l2 := by
  induction l1 with
  | nil => simp [listSumNat]
  | cons x xs ih =>
    rw [List.cons_append, listSumNat_cons, listSumNat_cons, ih]
    omega

private theorem listSumNat_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x, x ∈ l → f x ≤ g x) :
    listSumNat (l.map f) ≤ listSumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, listSumNat_cons]
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

private theorem listSumNat_range_mono (f : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    listSumNat ((List.range m).map f) ≤ listSumNat ((List.range n).map f) := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [List.range_succ, List.map_append, listSumNat_append]
    omega

private theorem length_le_of_nodup_inj {α β : Type} [DecidableEq β]
    (l1 : List α) (l2 : List β) (f : α → β)
    (hnodup : l1.Nodup)
    (hmem : ∀ x, x ∈ l1 → f x ∈ l2)
    (hinj : ∀ x y, x ∈ l1 → y ∈ l1 → f x = f y → x = y) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hxsnd⟩
    have hx2 : f x ∈ l2 := hmem x (List.Mem.head _)
    have hsub : xs.length ≤ (l2.erase (f x)).length := by
      apply ih (l2.erase (f x)) hxsnd
      · intro y hy
        have hy2 : f y ∈ l2 := hmem y (List.Mem.tail _ hy)
        have hne : f y ≠ f x := by
          intro heq
          have := hinj y x (List.Mem.tail _ hy) (List.Mem.head _) heq
          subst this
          exact hxnot hy
        exact (List.mem_erase_of_ne hne).mpr hy2
      · intro y z hy hz heq
        exact hinj y z (List.Mem.tail _ hy) (List.Mem.tail _ hz) heq
    have herase : (l2.erase (f x)).length + 1 = l2.length := by
      rw [List.length_erase_of_mem hx2]
      have hpos : 0 < l2.length := List.length_pos_of_mem hx2
      omega
    simp only [List.length_cons]
    omega

private theorem filter_length_le_of_inj {α β : Type} [DecidableEq β]
    (l1 : List α) (l2 : List β) (P : α → Bool) (Q : β → Bool) (f : α → β)
    (hnodup : l1.Nodup)
    (hmap : ∀ x, x ∈ l1 → P x = true → f x ∈ l2 ∧ Q (f x) = true)
    (hinj : ∀ x y, x ∈ l1 → y ∈ l1 → P x = true → P y = true → f x = f y → x = y) :
    (l1.filter P).length ≤ (l2.filter Q).length := by
  apply length_le_of_nodup_inj (l1.filter P) (l2.filter Q) f
  · exact hnodup.filter P
  · intro x hx
    rw [List.mem_filter] at hx ⊢
    exact hmap x hx.1 hx.2
  · intro x y hx hy heq
    rw [List.mem_filter] at hx hy
    exact hinj x y hx.1 hy.1 hx.2 hy.2 heq

-- Quadratic congruence counters

private def quadSols (a r : Nat) : Nat :=
  ((List.range a).filter (fun x => decide ((x * x + r) % a = 0))).length

private def oddQuadSols (a p : Nat) : Nat :=
  ((List.range a).filter (fun k => decide ((k * (k + 1) + (p + 1) / 4) % a = 0))).length

private theorem reducedCountForA_four_mul_le (p a : Nat) (ha : 1 ≤ a) :
    reducedCountForA (4 * p) a ≤ quadSols a p := by
  unfold reducedCountForA quadSols
  let f : Nat → Nat := fun j =>
    let b : Int := Int.ofNat j + 1 - Int.ofNat a
    ((b / 2) % (a : Int)).toNat
  apply filter_length_le_of_inj (List.range (2 * a)) (List.range a) _ _ f List.nodup_range
  · intro j hj hred
    have hjlt : j < 2 * a := List.mem_range.mp hj
    unfold isReducedPairBool at hred
    rw [if_neg (by omega)] at hred
    dsimp only at hred
    split at hred
    · cases hred
    · rename_i hmod0
      let b : Int := Int.ofNat j + 1 - Int.ofNat a
      have hmod : (b * b + Int.ofNat (4 * p)) % (4 * Int.ofNat a) = 0 := Decidable.not_not.mp hmod0
      have h4ad : (4 * (a : Int)) ∣ (b * b + (4 * p : Nat)) := Int.dvd_of_emod_eq_zero hmod
      rcases h4ad with ⟨c, hc⟩
      have hb_even : 2 ∣ b := by
        have h2 : (2 : Int) ∣ b * b := ⟨2 * (a : Int) * c - 2 * (p : Int), by
          have h4p : ((4 * p : Nat) : Int) = 4 * (p : Int) := by simp only [Int.natCast_mul]; rfl
          have h4ac : 2 * (2 * (a : Int) * c) = 4 * (a : Int) * c := by
            rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
          rw [Int.mul_sub 2, h4ac, ← Int.mul_assoc]
          have : 2 * 2 * (p : Int) = 4 * (p : Int) := rfl
          omega⟩
        by_cases hpar : b % 2 = 0
        · exact Int.dvd_of_emod_eq_zero hpar
        · have : (b * b) % 2 = 1 := by
            have h1 : b % 2 = 1 := by omega
            rw [Int.mul_emod, h1]; rfl
          have h0 : (b * b) % 2 = 0 := Int.emod_eq_zero_of_dvd h2
          omega
      rcases hb_even with ⟨b', hb'⟩
      have hb'div : b / 2 = b' := by rw [hb']; exact Int.mul_ediv_cancel_left b' (by omega)
      have ha_dvd : (a : Int) ∣ (b' * b' + (p : Int)) := ⟨c, by
        have h4p : ((4 * p : Nat) : Int) = 4 * (p : Int) := by simp only [Int.natCast_mul]; rfl
        have hbb : b * b = 4 * (b' * b') := by
          rw [hb', Int.mul_assoc, Int.mul_left_comm b' 2 b', ← Int.mul_assoc]; rfl
        rw [hbb, h4p, Int.mul_assoc] at hc
        omega⟩
      have haI : (0 : Int) < (a : Int) := by omega
      have hrem_nn : 0 ≤ (b / 2) % (a : Int) := Int.emod_nonneg _ (by omega)
      have hrem_lt : (b / 2) % (a : Int) < (a : Int) := Int.emod_lt_of_pos _ haI
      have hfx_lt : f j < a := by
        show ((b / 2) % (a : Int)).toNat < a
        omega
      refine ⟨List.mem_range.mpr hfx_lt, ?_⟩
      rw [decide_eq_true_eq]
      have hfxI : ((f j : Nat) : Int) = b' % (a : Int) := by
        show ((((b / 2) % (a : Int)).toNat : Nat) : Int) = b' % (a : Int)
        rw [hb'div]
        have : 0 ≤ b' % (a : Int) := Int.emod_nonneg _ (by omega)
        omega
      have hmodI : (((f j * f j + p : Nat) : Int)) % (a : Int) = 0 := by
        have hcast : ((f j * f j + p : Nat) : Int) = (f j : Int) * (f j : Int) + (p : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul]
        rw [hcast, hfxI, Int.add_emod, Int.mul_emod, Int.emod_emod,
            ← Int.mul_emod, ← Int.add_emod]
        exact Int.emod_eq_zero_of_dvd ha_dvd
      have hcast2 : (((f j * f j + p) % a : Nat) : Int) = (((f j * f j + p : Nat) : Int)) % (a : Int) := by
        rfl
      omega
  · intro j1 j2 hj1 hj2 hred1 hred2 hfeq
    have hj1lt : j1 < 2 * a := List.mem_range.mp hj1
    have hj2lt : j2 < 2 * a := List.mem_range.mp hj2
    have heven : ∀ j, isReducedPairBool (4 * p) a (Int.ofNat j + 1 - Int.ofNat a) = true →
        2 ∣ (Int.ofNat j + 1 - Int.ofNat a) := by
      intro j hred
      unfold isReducedPairBool at hred
      rw [if_neg (by omega)] at hred
      dsimp only at hred
      split at hred
      · cases hred
      · rename_i hmod0
        have hmod : ((Int.ofNat j + 1 - Int.ofNat a) * (Int.ofNat j + 1 - Int.ofNat a) +
            Int.ofNat (4 * p)) % (4 * Int.ofNat a) = 0 := Decidable.not_not.mp hmod0
        rcases Int.dvd_of_emod_eq_zero hmod with ⟨c, hc⟩
        have h2 : (2 : Int) ∣ (Int.ofNat j + 1 - Int.ofNat a) * (Int.ofNat j + 1 - Int.ofNat a) :=
          ⟨2 * (a : Int) * c - 2 * (p : Int), by
            have h4p : Int.ofNat (4 * p) = 4 * (p : Int) := by
              change ((4 * p : Nat) : Int) = 4 * (p : Int); simp only [Int.natCast_mul]; rfl
            have h4ac : 2 * (2 * (a : Int) * c) = 4 * Int.ofNat a * c := by
              rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
            rw [Int.mul_sub 2, h4ac, ← Int.mul_assoc]
            have : 2 * 2 * (p : Int) = 4 * (p : Int) := rfl
            omega⟩
        by_cases hpar : (Int.ofNat j + 1 - Int.ofNat a) % 2 = 0
        · exact Int.dvd_of_emod_eq_zero hpar
        · have h1 : (Int.ofNat j + 1 - Int.ofNat a) % 2 = 1 := by omega
          have hsq : ((Int.ofNat j + 1 - Int.ofNat a) * (Int.ofNat j + 1 - Int.ofNat a)) % 2 = 1 := by
            rw [Int.mul_emod, h1]; rfl
          have h0 := Int.emod_eq_zero_of_dvd h2
          omega
    rcases heven j1 hred1 with ⟨b1, hb1⟩
    rcases heven j2 hred2 with ⟨b2, hb2⟩
    have hd1 : (Int.ofNat j1 + 1 - Int.ofNat a) / 2 = b1 := by
      rw [hb1]; exact Int.mul_ediv_cancel_left b1 (by omega)
    have hd2 : (Int.ofNat j2 + 1 - Int.ofNat a) / 2 = b2 := by
      rw [hb2]; exact Int.mul_ediv_cancel_left b2 (by omega)
    have hrem_eq : b1 % (a : Int) = b2 % (a : Int) := by
      have h1 : 0 ≤ b1 % (a : Int) := Int.emod_nonneg _ (by omega)
      have h2 : 0 ≤ b2 % (a : Int) := Int.emod_nonneg _ (by omega)
      have hfeq' : (b1 % (a : Int)).toNat = (b2 % (a : Int)).toNat := by
        simpa only [f, hd1, hd2] using hfeq
      omega
    have hsub_dvd : (a : Int) ∣ (b1 - b2) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod, hrem_eq, Int.sub_self, Int.zero_emod]
    rcases hsub_dvd with ⟨q, hq⟩
    have hb1' : (j1 : Int) + 1 - (a : Int) = 2 * b1 := hb1
    have hb2' : (j2 : Int) + 1 - (a : Int) = 2 * b2 := hb2
    have hb1_lo : -(a : Int) < 2 * b1 := by omega
    have hb1_hi : 2 * b1 ≤ (a : Int) := by omega
    have hb2_lo : -(a : Int) < 2 * b2 := by omega
    have hb2_hi : 2 * b2 ≤ (a : Int) := by omega
    have hq0 : q = 0 := by
      by_cases hpos : 1 ≤ q
      · have : (a : Int) ≤ (a : Int) * q := by
          have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ (a : Int))
          rw [Int.mul_one] at this; exact this
        omega
      · by_cases hneg : q ≤ -1
        · have : (a : Int) * q ≤ -(a : Int) := by
            have : (a : Int) ≤ (a : Int) * (-q) := by
              have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ -q) (by omega : (0 : Int) ≤ (a : Int))
              rw [Int.mul_one] at this; exact this
            rw [Int.mul_neg] at this; omega
          omega
        · omega
    have hb_eq : b1 = b2 := by rw [hq0, Int.mul_zero] at hq; omega
    omega

private theorem reducedCountForA_odd_le (p a : Nat) (ha : 1 ≤ a) (hp3 : p % 4 = 3) :
    reducedCountForA p a ≤ oddQuadSols a p := by
  unfold reducedCountForA oddQuadSols
  let f : Nat → Nat := fun j =>
    let b : Int := Int.ofNat j + 1 - Int.ofNat a
    (((b - 1) / 2) % (a : Int)).toNat
  apply filter_length_le_of_inj (List.range (2 * a)) (List.range a) _ _ f List.nodup_range
  · intro j hj hred
    have hjlt : j < 2 * a := List.mem_range.mp hj
    unfold isReducedPairBool at hred
    rw [if_neg (by omega)] at hred
    dsimp only at hred
    split at hred
    · cases hred
    · rename_i hmod0
      let b : Int := Int.ofNat j + 1 - Int.ofNat a
      have hmod : (b * b + (p : Int)) % (4 * (a : Int)) = 0 := Decidable.not_not.mp hmod0
      rcases Int.dvd_of_emod_eq_zero hmod with ⟨c, hc⟩
      have hb_odd : 2 ∣ (b - 1) := by
        by_cases hpar : b % 2 = 1
        · apply Int.dvd_of_emod_eq_zero; omega
        · have h0 : b % 2 = 0 := by omega
          have hsq : (b * b) % 2 = 0 := by rw [Int.mul_emod, h0]; rfl
          have hp2 : (p : Int) % 2 = 1 := by omega
          have hsum : (b * b + (p : Int)) % 2 = 1 := by rw [Int.add_emod, hsq, hp2]; rfl
          have hsum0 : (b * b + (p : Int)) % 2 = 0 := by
            rw [hc]
            have : 4 * (a : Int) * c = 2 * (2 * (a : Int) * c) := by rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
            rw [this]; exact Int.mul_emod_right 2 _
          omega
      rcases hb_odd with ⟨k, hk⟩
      have hkdiv : (b - 1) / 2 = k := by rw [hk]; exact Int.mul_ediv_cancel_left k (by omega)
      have hb_eq : b = 2 * k + 1 := by omega
      have ha_dvd : (a : Int) ∣ (k * (k + 1) + (((p + 1) / 4 : Nat) : Int)) := by
        refine ⟨c, ?_⟩
        have hp4 : (p : Int) + 1 = 4 * (((p + 1) / 4 : Nat) : Int) := by omega
        have hbb : b * b = 4 * (k * (k + 1)) + 1 := by
          rw [hb_eq]
          simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
          have h4k : 2 * k * (2 * k) = 4 * (k * k) := by
            rw [Int.mul_assoc, Int.mul_left_comm k 2 k, ← Int.mul_assoc]; rfl
          omega
        rw [hbb, Int.mul_assoc] at hc
        omega
      have hrem_nn : 0 ≤ ((b - 1) / 2) % (a : Int) := Int.emod_nonneg _ (by omega)
      have hrem_lt : ((b - 1) / 2) % (a : Int) < (a : Int) := Int.emod_lt_of_pos _ (by omega)
      have hfx_lt : f j < a := by
        show (((b - 1) / 2) % (a : Int)).toNat < a
        omega
      refine ⟨List.mem_range.mpr hfx_lt, ?_⟩
      rw [decide_eq_true_eq]
      have hfxI : ((f j : Nat) : Int) = k % (a : Int) := by
        show (((((b - 1) / 2) % (a : Int)).toNat : Nat) : Int) = k % (a : Int)
        rw [hkdiv]
        have : 0 ≤ k % (a : Int) := Int.emod_nonneg _ (by omega)
        omega
      have hmodI : (((f j * (f j + 1) + (p + 1) / 4 : Nat) : Int)) % (a : Int) = 0 := by
        have hcast : ((f j * (f j + 1) + (p + 1) / 4 : Nat) : Int) =
            (f j : Int) * ((f j : Int) + 1) + (((p + 1) / 4 : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul]; rfl
        have h1 : (k % (a : Int) * (k % (a : Int) + 1) + (((p + 1) / 4 : Nat) : Int)) % (a : Int) =
            (k * (k + 1) + (((p + 1) / 4 : Nat) : Int)) % (a : Int) := by
          rw [Int.add_emod, Int.mul_emod, Int.emod_emod, Int.add_emod (k % (a : Int)) 1,
              Int.emod_emod, ← Int.add_emod k 1, ← Int.mul_emod k (k + 1), ← Int.add_emod]
        rw [hcast, hfxI, h1]
        exact Int.emod_eq_zero_of_dvd ha_dvd
      have hcast2 : (((f j * (f j + 1) + (p + 1) / 4) % a : Nat) : Int) =
          (((f j * (f j + 1) + (p + 1) / 4 : Nat) : Int)) % (a : Int) := rfl
      omega
  · intro j1 j2 hj1 hj2 hred1 hred2 hfeq
    have hj1lt : j1 < 2 * a := List.mem_range.mp hj1
    have hj2lt : j2 < 2 * a := List.mem_range.mp hj2
    have hodd : ∀ j, isReducedPairBool p a (Int.ofNat j + 1 - Int.ofNat a) = true →
        2 ∣ (Int.ofNat j + 1 - Int.ofNat a - 1) := by
      intro j hred
      unfold isReducedPairBool at hred
      rw [if_neg (by omega)] at hred
      dsimp only at hred
      split at hred
      · cases hred
      · rename_i hmod0
        let b : Int := Int.ofNat j + 1 - Int.ofNat a
        have hmod : (b * b + (p : Int)) % (4 * (a : Int)) = 0 := Decidable.not_not.mp hmod0
        rcases Int.dvd_of_emod_eq_zero hmod with ⟨c, hc⟩
        by_cases hpar : b % 2 = 1
        · apply Int.dvd_of_emod_eq_zero; omega
        · have h0 : b % 2 = 0 := by omega
          have hsq : (b * b) % 2 = 0 := by rw [Int.mul_emod, h0]; rfl
          have hp2 : (p : Int) % 2 = 1 := by omega
          have hsum : (b * b + (p : Int)) % 2 = 1 := by rw [Int.add_emod, hsq, hp2]; rfl
          have hsum0 : (b * b + (p : Int)) % 2 = 0 := by
            rw [hc]
            have : 4 * (a : Int) * c = 2 * (2 * (a : Int) * c) := by rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
            rw [this]; exact Int.mul_emod_right 2 _
          omega
    rcases hodd j1 hred1 with ⟨k1, hk1⟩
    rcases hodd j2 hred2 with ⟨k2, hk2⟩
    have hd1 : (Int.ofNat j1 + 1 - Int.ofNat a - 1) / 2 = k1 := by
      rw [hk1]; exact Int.mul_ediv_cancel_left k1 (by omega)
    have hd2 : (Int.ofNat j2 + 1 - Int.ofNat a - 1) / 2 = k2 := by
      rw [hk2]; exact Int.mul_ediv_cancel_left k2 (by omega)
    have hrem_eq : k1 % (a : Int) = k2 % (a : Int) := by
      have h1 : 0 ≤ k1 % (a : Int) := Int.emod_nonneg _ (by omega)
      have h2 : 0 ≤ k2 % (a : Int) := Int.emod_nonneg _ (by omega)
      have hfeq' : (k1 % (a : Int)).toNat = (k2 % (a : Int)).toNat := by
        simpa only [f, hd1, hd2] using hfeq
      omega
    have hsub_dvd : (a : Int) ∣ (k1 - k2) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod, hrem_eq, Int.sub_self, Int.zero_emod]
    rcases hsub_dvd with ⟨q, hq⟩
    have hk1' : (j1 : Int) + 1 - (a : Int) - 1 = 2 * k1 := hk1
    have hk2' : (j2 : Int) + 1 - (a : Int) - 1 = 2 * k2 := hk2
    have hk1_lo : -(a : Int) < 2 * k1 + 1 := by omega
    have hk1_hi : 2 * k1 + 1 ≤ (a : Int) := by omega
    have hk2_lo : -(a : Int) < 2 * k2 + 1 := by omega
    have hk2_hi : 2 * k2 + 1 ≤ (a : Int) := by omega
    have hq0 : q = 0 := by
      by_cases hpos : 1 ≤ q
      · have : (a : Int) ≤ (a : Int) * q := by
          have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ (a : Int))
          rw [Int.mul_one] at this; exact this
        omega
      · by_cases hneg : q ≤ -1
        · have : (a : Int) * q ≤ -(a : Int) := by
            have : (a : Int) ≤ (a : Int) * (-q) := by
              have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ -q) (by omega : (0 : Int) ≤ (a : Int))
              rw [Int.mul_one] at this; exact this
            rw [Int.mul_neg] at this; omega
          omega
        · omega
    have hk_eq : k1 = k2 := by rw [hq0, Int.mul_zero] at hq; omega
    omega

-- ============================================================================
-- Section 5: Multiplicativity & Prime-Power Bounds for quadSols / oddQuadSols
-- ============================================================================

private def listProd {α β : Type} (l1 : List α) (l2 : List β) : List (α × β) :=
  l1.flatMap (fun a => l2.map (fun b => (a, b)))

private theorem listProd_length {α β : Type} (l1 : List α) (l2 : List β) :
    (listProd l1 l2).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp [listProd]
  | cons a as ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map,
               List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem mem_listProd {α β : Type} {l1 : List α} {l2 : List β} {a : α} {b : β} :
    (a, b) ∈ listProd l1 l2 ↔ a ∈ l1 ∧ b ∈ l2 := by
  unfold listProd
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a', ha', hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b', hb', heq⟩
    cases heq
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private theorem mod_eq_imp_eq_of_coprime {m n x y : Nat}
    (hcop : Nat.Coprime m n) (hx : x < m * n) (hy : y < m * n)
    (hm : x % m = y % m) (hn : x % n = y % n) : x = y := by
  by_cases hle : y ≤ x
  · have hdm : m ∣ (x - y) := by
      apply Nat.dvd_of_mod_eq_zero
      have h1 : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
      have h2 : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
      have : x - y = m * (x / m - y / m) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [this]; exact Nat.mul_mod_right m _
    have hdn : n ∣ (x - y) := by
      apply Nat.dvd_of_mod_eq_zero
      have h1 : x = n * (x / n) + x % n := (Nat.div_add_mod x n).symm
      have h2 : y = n * (y / n) + y % n := (Nat.div_add_mod y n).symm
      have : x - y = n * (x / n - y / n) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [this]; exact Nat.mul_mod_right n _
    have hdmn : m * n ∣ (x - y) := hcop.mul_dvd_of_dvd_of_dvd hdm hdn
    rcases hdmn with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : m * n ≤ m * n * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · have hle' : x ≤ y := by omega
    have hdm : m ∣ (y - x) := by
      apply Nat.dvd_of_mod_eq_zero
      have h1 : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
      have h2 : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
      have : y - x = m * (y / m - x / m) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [this]; exact Nat.mul_mod_right m _
    have hdn : n ∣ (y - x) := by
      apply Nat.dvd_of_mod_eq_zero
      have h1 : x = n * (x / n) + x % n := (Nat.div_add_mod x n).symm
      have h2 : y = n * (y / n) + y % n := (Nat.div_add_mod y n).symm
      have : y - x = n * (y / n - x / n) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [this]; exact Nat.mul_mod_right n _
    have hdmn : m * n ∣ (y - x) := hcop.mul_dvd_of_dvd_of_dvd hdm hdn
    rcases hdmn with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : m * n ≤ m * n * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega

private theorem quadSols_mul_le {m n r : Nat} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    quadSols (m * n) r ≤ quadSols m r * quadSols n r := by
  unfold quadSols
  rw [← listProd_length]
  apply length_le_of_nodup_inj _ _ (fun x => (x % m, x % n)) (List.nodup_range.filter _)
  · intro x hx
    rw [List.mem_filter] at hx
    have hmod : (x * x + r) % (m * n) = 0 := of_decide_eq_true hx.2
    have hdvd : m * n ∣ (x * x + r) := Nat.dvd_of_mod_eq_zero hmod
    have hdm : m ∣ (x * x + r) := Nat.dvd_trans (Nat.dvd_mul_right m n) hdvd
    have hdn : n ∣ (x * x + r) := Nat.dvd_trans (Nat.dvd_mul_left n m) hdvd
    rw [mem_listProd, List.mem_filter, List.mem_filter, List.mem_range, List.mem_range,
        decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨⟨Nat.mod_lt x hm, ?_⟩, ⟨Nat.mod_lt x hn, ?_⟩⟩
    · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hdm
    · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hdn
  · intro x y hx hy heq
    rw [List.mem_filter, List.mem_range] at hx hy
    have h1 : x % m = y % m := congrArg Prod.fst heq
    have h2 : x % n = y % n := congrArg Prod.snd heq
    exact mod_eq_imp_eq_of_coprime hcop hx.1 hy.1 h1 h2

private theorem oddQuadSols_mul_le {m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    oddQuadSols (m * n) p ≤ oddQuadSols m p * oddQuadSols n p := by
  unfold oddQuadSols
  rw [← listProd_length]
  apply length_le_of_nodup_inj _ _ (fun k => (k % m, k % n)) (List.nodup_range.filter _)
  · intro k hk
    rw [List.mem_filter] at hk
    have hmod : (k * (k + 1) + (p + 1) / 4) % (m * n) = 0 := of_decide_eq_true hk.2
    have hdvd : m * n ∣ (k * (k + 1) + (p + 1) / 4) := Nat.dvd_of_mod_eq_zero hmod
    have hdm : m ∣ (k * (k + 1) + (p + 1) / 4) := Nat.dvd_trans (Nat.dvd_mul_right m n) hdvd
    have hdn : n ∣ (k * (k + 1) + (p + 1) / 4) := Nat.dvd_trans (Nat.dvd_mul_left n m) hdvd
    rw [mem_listProd, List.mem_filter, List.mem_filter, List.mem_range, List.mem_range,
        decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨⟨Nat.mod_lt k hm, ?_⟩, ⟨Nat.mod_lt k hn, ?_⟩⟩
    · have h1 : (k % m * (k % m + 1) + (p + 1) / 4) % m = (k * (k + 1) + (p + 1) / 4) % m := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.add_mod (k % m) 1, Nat.mod_mod,
            ← Nat.add_mod k 1, ← Nat.mul_mod k (k + 1), ← Nat.add_mod]
      rw [h1]; exact Nat.mod_eq_zero_of_dvd hdm
    · have h1 : (k % n * (k % n + 1) + (p + 1) / 4) % n = (k * (k + 1) + (p + 1) / 4) % n := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.add_mod (k % n) 1, Nat.mod_mod,
            ← Nat.add_mod k 1, ← Nat.mul_mod k (k + 1), ← Nat.add_mod]
      rw [h1]; exact Nat.mod_eq_zero_of_dvd hdn
  · intro x y hx hy heq
    rw [List.mem_filter, List.mem_range] at hx hy
    have h1 : x % m = y % m := congrArg Prod.fst heq
    have h2 : x % n = y % n := congrArg Prod.snd heq
    exact mod_eq_imp_eq_of_coprime hcop hx.1 hy.1 h1 h2

private theorem length_le_of_subset_list {α : Type} [DecidableEq α]
    (l s : List α) (hnd : l.Nodup) (hsub : ∀ x, x ∈ l → x ∈ s) :
    l.length ≤ s.length :=
  length_le_of_nodup_inj l s id hnd hsub (fun _ _ _ _ h => h)

private theorem coprime_pow_left {q e b : Nat} (hq : IsPrime q) (hnd : ¬ (q ∣ b)) :
    Nat.Coprime (q ^ e) b := by
  induction e with
  | zero => simp [Nat.Coprime]
  | succ e ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_left ih (isPrime_gcd_eq_one_of_not_dvd hq hnd)

private theorem quadSols_odd_prime_pow_le {q e r : Nat}
    (hq : IsPrime q) (hq_odd : q % 2 = 1) (he : 1 ≤ e) (hnd : ¬ (q ∣ r)) :
    quadSols (q ^ e) r ≤ 2 := by
  unfold quadSols
  let L := (List.range (q ^ e)).filter (fun x => decide ((x * x + r) % (q ^ e) = 0))
  change L.length ≤ 2
  cases hL : L with
  | nil => exact Nat.zero_le 2
  | cons x0 xs =>
    have hx0_mem : x0 ∈ L := by rw [hL]; exact List.Mem.head _
    have hx0_lt : x0 < q ^ e := (List.mem_range.mp (List.mem_filter.mp hx0_mem).1)
    have hx0_dvd : q ^ e ∣ (x0 * x0 + r) :=
      Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.mem_filter.mp hx0_mem).2)
    have hq_dvd_qe : q ∣ q ^ e := by
      cases e with
      | zero => omega
      | succ e' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left q _
    have hnd_x0 : ¬ (q ∣ x0) := by
      intro hqx0
      apply hnd
      have h1 : q ∣ x0 * x0 + r := Nat.dvd_trans hq_dvd_qe hx0_dvd
      have h2 : q ∣ x0 * x0 := Nat.dvd_trans hqx0 (Nat.dvd_mul_right x0 x0)
      exact (Nat.dvd_add_right h2).mp h1
    have hsub : ∀ x, x ∈ L → x ∈ [x0, q ^ e - x0] := by
      intro x hx
      have hx_lt : x < q ^ e := List.mem_range.mp (List.mem_filter.mp hx).1
      have hx_dvd : q ^ e ∣ (x * x + r) :=
        Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.mem_filter.mp hx).2)
      -- In Int: q^e | (x - x0)(x + x0)
      have hdiff_dvd : ((q ^ e : Nat) : Int) ∣ (((x : Int) - (x0 : Int)) * ((x : Int) + (x0 : Int))) := by
        rcases hx_dvd with ⟨c1, hc1⟩
        rcases hx0_dvd with ⟨c2, hc2⟩
        refine ⟨(c1 : Int) - (c2 : Int), ?_⟩
        have h1 : (x : Int) * (x : Int) + (r : Int) = (q ^ e : Nat) * (c1 : Int) := by have := congrArg (fun n : Nat => (n : Int)) hc1; simpa only [Int.natCast_add, Int.natCast_mul] using this
        have h2 : (x0 : Int) * (x0 : Int) + (r : Int) = (q ^ e : Nat) * (c2 : Int) := by have := congrArg (fun n : Nat => (n : Int)) hc2; simpa only [Int.natCast_add, Int.natCast_mul] using this
        have h3 : ((x : Int) - (x0 : Int)) * ((x : Int) + (x0 : Int)) =
            (x : Int) * (x : Int) - (x0 : Int) * (x0 : Int) := by
          simp only [Int.sub_mul, Int.mul_add]; rw [Int.mul_comm (x0 : Int) (x : Int)]; omega
        rw [h3, Int.mul_sub]; omega
      -- Either q ∤ (x - x0) or q ∤ (x + x0)
      have hnotboth : ¬ ((q : Int) ∣ ((x : Int) - (x0 : Int)) ∧ (q : Int) ∣ ((x : Int) + (x0 : Int))) := by
        rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
        have h2x0 : (q : Int) ∣ (2 * (x0 : Int)) := ⟨k2 - k1, by rw [Int.mul_sub]; omega⟩
        have h2x0N : q ∣ 2 * x0 := Int.ofNat_dvd.mp h2x0
        rcases isPrime_dvd_mul hq h2x0N with hq2 | hqx0
        · have := Nat.le_of_dvd (by omega) hq2
          have := hq.1
          omega
        · exact hnd_x0 hqx0
      by_cases hq_sub_m : ((x : Int) - (x0 : Int)).natAbs % q = 0
      · have hq_sub : q ∣ ((x : Int) - (x0 : Int)).natAbs := Nat.dvd_of_mod_eq_zero hq_sub_m
        have hq_add : ¬ (q ∣ (x + x0)) := by
          intro hqa
          apply hnotboth
          refine ⟨?_, Int.ofNat_dvd.mpr hqa⟩
          exact Int.ofNat_dvd_left.mpr hq_sub
        have hcop : Nat.Coprime (q ^ e) (x + x0) := coprime_pow_left hq hq_add
        have hnat_dvd : q ^ e ∣ ((x : Int) - (x0 : Int)).natAbs * (x + x0) := by
          have : (((x : Int) - (x0 : Int)) * ((x : Int) + (x0 : Int))).natAbs =
              ((x : Int) - (x0 : Int)).natAbs * (x + x0) := by
            rw [Int.natAbs_mul]; rfl
          rw [← this]
          exact Int.ofNat_dvd_left.mp hdiff_dvd
        have hqe_sub : q ^ e ∣ ((x : Int) - (x0 : Int)).natAbs := hcop.dvd_of_dvd_mul_right hnat_dvd
        rcases hqe_sub with ⟨t, ht⟩
        cases t with
        | zero =>
          have : x = x0 := by omega
          subst this; exact List.Mem.head _
        | succ t' =>
          have : q ^ e ≤ q ^ e * (t' + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
      · have hq_sub : ¬ (q ∣ ((x : Int) - (x0 : Int)).natAbs) := fun h => hq_sub_m (Nat.mod_eq_zero_of_dvd h)
        have hcop : Nat.Coprime (q ^ e) ((x : Int) - (x0 : Int)).natAbs := coprime_pow_left hq hq_sub
        have hnat_dvd : q ^ e ∣ ((x : Int) - (x0 : Int)).natAbs * (x + x0) := by
          have : (((x : Int) - (x0 : Int)) * ((x : Int) + (x0 : Int))).natAbs =
              ((x : Int) - (x0 : Int)).natAbs * (x + x0) := by
            rw [Int.natAbs_mul]; rfl
          rw [← this]
          exact Int.ofNat_dvd_left.mp hdiff_dvd
        have hqe_add : q ^ e ∣ (x + x0) := hcop.dvd_of_dvd_mul_left hnat_dvd
        rcases hqe_add with ⟨t, ht⟩
        cases t with
        | zero =>
          have : x0 = 0 := by omega
          subst this; exact False.elim (hnd_x0 (Nat.dvd_zero q))
        | succ t' =>
          cases t' with
          | zero =>
            have : x = q ^ e - x0 := by omega
            subst this; exact List.Mem.tail _ (List.Mem.head _)
          | succ t'' =>
            have : q ^ e * 2 ≤ q ^ e * (t'' + 1 + 1) := Nat.mul_le_mul_left (q ^ e) (by omega)
            omega
    have hlen := length_le_of_subset_list L [x0, q ^ e - x0] (List.nodup_range.filter _) hsub
    rw [← hL]; exact hlen

private theorem quadSols_two_pow_le (e r : Nat) (hr : r % 2 = 1) :
    quadSols (2 ^ e) r ≤ (if e ≤ 1 then 1 else if e = 2 then 2 else 4) := by
  match e with
  | 0 =>
    unfold quadSols
    have : ((List.range 1).filter (fun x => decide ((x * x + r) % 1 = 0))).length ≤ (List.range 1).length :=
      List.length_filter_le _ _
    simpa using this
  | 1 =>
    unfold quadSols
    have h0 : r % 2 ≠ 0 := by omega
    have h1 : (1 + r) % 2 = 0 := by omega
    simp [List.range_succ, List.filter_nil, h0, h1]
  | 2 =>
    unfold quadSols
    have h0 : decide ((0 * 0 + r) % 4 = 0) = false := by
      rw [decide_eq_false_iff_not]; omega
    have h2 : decide ((2 * 2 + r) % 4 = 0) = false := by
      rw [decide_eq_false_iff_not]; omega
    have hsub : ∀ x, x ∈ (List.range 4).filter (fun x => decide ((x * x + r) % 4 = 0)) →
        x ∈ [1, 3] := by
      intro x hx
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
      rcases hx with ⟨hxlt, hxm⟩
      have hxodd : x = 1 ∨ x = 3 := by
        have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · omega
        · exact Or.inl rfl
        · omega
        · exact Or.inr rfl
      rcases hxodd with rfl | rfl
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
    exact length_le_of_subset_list _ [1, 3] (List.nodup_range.filter _) hsub
  | e' + 3 =>
    have hif : (if e' + 3 ≤ 1 then 1 else if e' + 3 = 2 then 2 else 4) = 4 := by rw [if_neg (by omega), if_neg (by omega)]
    rw [hif]
    unfold quadSols
    let N := 2 ^ (e' + 3)
    let H := 2 ^ (e' + 2)
    have hNH : N = 2 * H := by
      show 2 ^ (e' + 3) = 2 * 2 ^ (e' + 2)
      rw [Nat.pow_succ, Nat.mul_comm]
    have hH_pos : 0 < H := Nat.pow_pos (by omega)
    let L := (List.range N).filter (fun x => decide ((x * x + r) % N = 0))
    change L.length ≤ 4
    cases hL : L with
    | nil => exact Nat.zero_le 4
    | cons x0 xs =>
      have hx0_mem : x0 ∈ L := by rw [hL]; exact List.Mem.head _
      have hx0_lt : x0 < N := List.mem_range.mp (List.mem_filter.mp hx0_mem).1
      have hx0_dvd : N ∣ (x0 * x0 + r) :=
        Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.mem_filter.mp hx0_mem).2)
      have hx0_odd : x0 % 2 = 1 := by
        have h2N : 2 ∣ N := ⟨H, hNH⟩
        have h2 : 2 ∣ (x0 * x0 + r) := Nat.dvd_trans h2N hx0_dvd
        have : (x0 * x0 + r) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
        rw [Nat.add_mod, Nat.mul_mod] at this
        have hpar : x0 % 2 = 0 ∨ x0 % 2 = 1 := by omega
        rcases hpar with h0 | h1
        · rw [h0] at this; omega
        · exact h1
      let S : List Nat := [x0, (x0 + H) % N, N - x0, (N - x0 + H) % N]
      have hsub : ∀ x, x ∈ L → x ∈ S := by
        intro x hx
        have hx_lt : x < N := List.mem_range.mp (List.mem_filter.mp hx).1
        have hx_dvd : N ∣ (x * x + r) :=
          Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.mem_filter.mp hx).2)
        have hx_odd : x % 2 = 1 := by
          have h2N : 2 ∣ N := ⟨H, hNH⟩
          have h2 : 2 ∣ (x * x + r) := Nat.dvd_trans h2N hx_dvd
          have : (x * x + r) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
          rw [Nat.add_mod, Nat.mul_mod] at this
          have hpar : x % 2 = 0 ∨ x % 2 = 1 := by omega
          rcases hpar with h0 | h1
          · rw [h0] at this; omega
          · exact h1
        have hdiff_dvd : (N : Int) ∣ (((x : Int) - (x0 : Int)) * ((x : Int) + (x0 : Int))) := by
          rcases hx_dvd with ⟨c1, hc1⟩
          rcases hx0_dvd with ⟨c2, hc2⟩
          refine ⟨(c1 : Int) - (c2 : Int), ?_⟩
          have h1 : (x : Int) * (x : Int) + (r : Int) = (N : Int) * (c1 : Int) := by have := congrArg (fun n : Nat => (n : Int)) hc1; simpa only [Int.natCast_add, Int.natCast_mul] using this
          have h2 : (x0 : Int) * (x0 : Int) + (r : Int) = (N : Int) * (c2 : Int) := by have := congrArg (fun n : Nat => (n : Int)) hc2; simpa only [Int.natCast_add, Int.natCast_mul] using this
          have h3 : ((x : Int) - (x0 : Int)) * ((x : Int) + (x0 : Int)) =
              (x : Int) * (x : Int) - (x0 : Int) * (x0 : Int) := by
            simp only [Int.sub_mul, Int.mul_add]; rw [Int.mul_comm (x0 : Int) (x : Int)]; omega
          rw [h3, Int.mul_sub]; omega
        -- One of ((x - x0)/2) and ((x + x0)/2) is odd, so H = 2^(e'+2) divides either |x-x0| or x+x0
        have ha_even : 2 ∣ ((x : Int) - (x0 : Int)).natAbs := by omega
        have hb_even : 2 ∣ (x + x0) := by omega
        rcases ha_even with ⟨u, hu⟩
        rcases hb_even with ⟨v, hv⟩
        have huv_dvd : 2 ^ (e' + 1) ∣ u * v := by
          have hnat : N ∣ ((x : Int) - (x0 : Int)).natAbs * (x + x0) := by
            have : (((x : Int) - (x0 : Int)) * ((x : Int) + (x0 : Int))).natAbs =
                ((x : Int) - (x0 : Int)).natAbs * (x + x0) := by rw [Int.natAbs_mul]; rfl
            rw [← this]; exact Int.ofNat_dvd_left.mp hdiff_dvd
          rw [hu, hv] at hnat
          have hN4 : N = 4 * 2 ^ (e' + 1) := by
            show 2 ^ (e' + 3) = 4 * 2 ^ (e' + 1)
            rw [Nat.pow_succ, Nat.pow_succ]; omega
          rw [hN4] at hnat
          have h4uv : 2 * u * (2 * v) = 4 * (u * v) := by
            rw [Nat.mul_assoc 2 u (2 * v), Nat.mul_left_comm u 2 v, ← Nat.mul_assoc 2 2]
          rw [h4uv] at hnat
          exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 4)).mp hnat
        have hnotboth2 : ¬ (2 ∣ u ∧ 2 ∣ v) := by
          rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩
          -- Then 4 | |x - x0| and 4 | (x + x0), so 4 | 2*x0, so 2 | x0, contradiction!
          have h1 : 4 ∣ ((x : Int) - (x0 : Int)).natAbs := ⟨u', by omega⟩
          have h2 : 4 ∣ (x + x0) := ⟨v', by omega⟩
          omega
        have h2prime : IsPrime 2 := isPrime_of_bool 2 (by decide)
        by_cases hu2_m : u % 2 = 0
        · have hu2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero hu2_m
          have hv_odd : ¬ (2 ∣ v) := fun h => hnotboth2 ⟨hu2, h⟩
          have hcop : Nat.Coprime (2 ^ (e' + 1)) v := coprime_pow_left h2prime hv_odd
          have hdu : 2 ^ (e' + 1) ∣ u := hcop.dvd_of_dvd_mul_right huv_dvd
          have hH_sub : H ∣ ((x : Int) - (x0 : Int)).natAbs := by
            rcases hdu with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            have hH2 : H = 2 * 2 ^ (e' + 1) := by
              show 2 ^ (e' + 2) = 2 * 2 ^ (e' + 1); rw [Nat.pow_succ, Nat.mul_comm]
            rw [hu, ht, hH2, Nat.mul_assoc]
          rcases hH_sub with ⟨t, ht⟩
          have ht_cases : t = 0 ∨ t = 1 := by
            by_cases h2t : 2 ≤ t
            · have : H * 2 ≤ H * t := Nat.mul_le_mul_left H h2t
              omega
            · omega
          rcases ht_cases with rfl | rfl
          · have : x = x0 := by omega
            subst this; exact List.Mem.head _
          · have : x = (x0 + H) % N := by
              by_cases hlt : x0 + H < N
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · have hge : N ≤ x0 + H := by omega
                have hlt2 : x0 + H - N < N := by omega
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]; omega
            subst this; exact List.Mem.tail _ (List.Mem.head _)
        · have hu2 : ¬ (2 ∣ u) := fun h => hu2_m (Nat.mod_eq_zero_of_dvd h)
          have hcop : Nat.Coprime (2 ^ (e' + 1)) u := coprime_pow_left h2prime hu2
          have hdv : 2 ^ (e' + 1) ∣ v := hcop.dvd_of_dvd_mul_left huv_dvd
          have hH_add : H ∣ (x + x0) := by
            rcases hdv with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            have hH2 : H = 2 * 2 ^ (e' + 1) := by
              show 2 ^ (e' + 2) = 2 * 2 ^ (e' + 1); rw [Nat.pow_succ, Nat.mul_comm]
            rw [hv, ht, hH2, Nat.mul_assoc]
          rcases hH_add with ⟨t, ht⟩
          have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by
            by_cases ht0 : t = 0
            · rw [ht0, Nat.mul_zero] at ht; omega
            by_cases ht4 : 4 ≤ t
            · have : H * 4 ≤ H * t := Nat.mul_le_mul_left H ht4
              omega
            · omega
          rcases ht_cases with rfl | rfl | rfl
          · have : x = (N - x0 + H) % N := by
              have hge : N ≤ N - x0 + H := by omega
              have hlt2 : N - x0 + H - N < N := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]; omega
            subst this; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          · have : x = N - x0 := by omega
            subst this; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          · have : x = (N - x0 + H) % N := by
              have hlt2 : N - x0 + H < N := by omega
              rw [Nat.mod_eq_of_lt hlt2]; omega
            subst this; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have hlen := length_le_of_subset_list L S (List.nodup_range.filter _) hsub
      rw [← hL]; exact hlen

private theorem oddQuadSols_prime_pow_le {q e p : Nat}
    (hq : IsPrime q) (he : 1 ≤ e) (hp3 : p % 4 = 3) (hnd : ¬ (q ∣ p)) :
    oddQuadSols (q ^ e) p ≤ 2 := by
  unfold oddQuadSols
  let N := q ^ e
  let c := (p + 1) / 4
  let L := (List.range N).filter (fun k => decide ((k * (k + 1) + c) % N = 0))
  change L.length ≤ 2
  cases hL : L with
  | nil => exact Nat.zero_le 2
  | cons k0 ks =>
    have hk0_mem : k0 ∈ L := by rw [hL]; exact List.Mem.head _
    have hk0_lt : k0 < N := List.mem_range.mp (List.mem_filter.mp hk0_mem).1
    have hk0_dvd : N ∣ (k0 * (k0 + 1) + c) :=
      Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.mem_filter.mp hk0_mem).2)
    have hq_dvd_N : q ∣ N := by
      cases e with
      | zero => omega
      | succ e' => show q ∣ q ^ (e' + 1); rw [Nat.pow_succ]; exact Nat.dvd_mul_left q _
    have hnd_2k0 : ¬ (q ∣ (2 * k0 + 1)) := by
      intro hq2k
      apply hnd
      have h1 : q ∣ (2 * k0 + 1) * (2 * k0 + 1) + p := by
        have h4 : (2 * k0 + 1) * (2 * k0 + 1) + p = 4 * (k0 * (k0 + 1) + c) := by
          have hp4 : p + 1 = 4 * c := by omega
          have : (2 * k0 + 1) * (2 * k0 + 1) = 4 * (k0 * (k0 + 1)) + 1 := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            have h4k : 2 * k0 * (2 * k0) = 4 * (k0 * k0) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm k0 2 k0, ← Nat.mul_assoc]
            omega
          omega
        rw [h4]
        exact Nat.dvd_trans (Nat.dvd_trans hq_dvd_N hk0_dvd) (Nat.dvd_mul_left _ 4)
      have h2 : q ∣ (2 * k0 + 1) * (2 * k0 + 1) := Nat.dvd_trans hq2k (Nat.dvd_mul_right _ _)
      exact (Nat.dvd_add_right h2).mp h1
    let k1 : Nat := (N - 1 - k0) % N
    have hsub : ∀ k, k ∈ L → k ∈ [k0, k1] := by
      intro k hk
      have hk_lt : k < N := List.mem_range.mp (List.mem_filter.mp hk).1
      have hk_dvd : N ∣ (k * (k + 1) + c) :=
        Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.mem_filter.mp hk).2)
      have hdiff_dvd : (N : Int) ∣ (((k : Int) - (k0 : Int)) * ((k : Int) + (k0 : Int) + 1)) := by
        rcases hk_dvd with ⟨d1, hd1⟩
        rcases hk0_dvd with ⟨d2, hd2⟩
        refine ⟨(d1 : Int) - (d2 : Int), ?_⟩
        have h1 : (k : Int) * ((k : Int) + 1) + (c : Int) = (N : Int) * (d1 : Int) := by have := congrArg (fun n : Nat => (n : Int)) hd1; simpa only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] using this
        have h2 : (k0 : Int) * ((k0 : Int) + 1) + (c : Int) = (N : Int) * (d2 : Int) := by have := congrArg (fun n : Nat => (n : Int)) hd2; simpa only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] using this
        have h3 : ((k : Int) - (k0 : Int)) * ((k : Int) + (k0 : Int) + 1) =
            (k : Int) * ((k : Int) + 1) - (k0 : Int) * ((k0 : Int) + 1) := by
          simp only [Int.sub_mul, Int.mul_add]; rw [Int.mul_comm (k0 : Int) (k : Int)]; omega
        rw [h3, Int.mul_sub]; omega
      have hnotboth : ¬ ((q : Int) ∣ ((k : Int) - (k0 : Int)) ∧ (q : Int) ∣ ((k : Int) + (k0 : Int) + 1)) := by
        rintro ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
        have h2k0 : (q : Int) ∣ ((2 * k0 + 1 : Nat) : Int) := ⟨t2 - t1, by rw [Int.mul_sub]; omega⟩
        exact hnd_2k0 (Int.ofNat_dvd.mp h2k0)
      by_cases hq_sub_m : ((k : Int) - (k0 : Int)).natAbs % q = 0
      · have hq_sub : q ∣ ((k : Int) - (k0 : Int)).natAbs := Nat.dvd_of_mod_eq_zero hq_sub_m
        have hq_add : ¬ (q ∣ (k + k0 + 1)) := by
          intro hqa
          apply hnotboth
          exact ⟨Int.ofNat_dvd_left.mpr hq_sub, Int.ofNat_dvd.mpr hqa⟩
        have hcop : Nat.Coprime N (k + k0 + 1) := coprime_pow_left hq hq_add
        have hnat_dvd : N ∣ ((k : Int) - (k0 : Int)).natAbs * (k + k0 + 1) := by
          have : (((k : Int) - (k0 : Int)) * ((k : Int) + (k0 : Int) + 1)).natAbs =
              ((k : Int) - (k0 : Int)).natAbs * (k + k0 + 1) := by rw [Int.natAbs_mul]; rfl
          rw [← this]; exact Int.ofNat_dvd_left.mp hdiff_dvd
        have hN_sub : N ∣ ((k : Int) - (k0 : Int)).natAbs := hcop.dvd_of_dvd_mul_right hnat_dvd
        rcases hN_sub with ⟨t, ht⟩
        cases t with
        | zero =>
          have : k = k0 := by omega
          subst this; exact List.Mem.head _
        | succ t' =>
          have : N ≤ N * (t' + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
      · have hq_sub : ¬ (q ∣ ((k : Int) - (k0 : Int)).natAbs) := fun h => hq_sub_m (Nat.mod_eq_zero_of_dvd h)
        have hcop : Nat.Coprime N ((k : Int) - (k0 : Int)).natAbs := coprime_pow_left hq hq_sub
        have hnat_dvd : N ∣ ((k : Int) - (k0 : Int)).natAbs * (k + k0 + 1) := by
          have : (((k : Int) - (k0 : Int)) * ((k : Int) + (k0 : Int) + 1)).natAbs =
              ((k : Int) - (k0 : Int)).natAbs * (k + k0 + 1) := by rw [Int.natAbs_mul]; rfl
          rw [← this]; exact Int.ofNat_dvd_left.mp hdiff_dvd
        have hN_add : N ∣ (k + k0 + 1) := hcop.dvd_of_dvd_mul_left hnat_dvd
        rcases hN_add with ⟨t, ht⟩
        cases t with
        | zero => omega
        | succ t' =>
          cases t' with
          | zero =>
            have : k = k1 := by
              show k = (N - 1 - k0) % N
              have : N - 1 - k0 < N := by omega
              rw [Nat.mod_eq_of_lt this]; omega
            subst this; exact List.Mem.tail _ (List.Mem.head _)
          | succ t'' =>
            have : N * 2 ≤ N * (t'' + 1 + 1) := Nat.mul_le_mul_left N (by omega)
            omega
    have hlen := length_le_of_subset_list L [k0, k1] (List.nodup_range.filter _) hsub
    rw [← hL]; exact hlen

-- ============================================================================
-- Section 6: Prime-Factorization Upper Bounds (omegaBound4, twoPowOmega, tau)
-- ============================================================================

/-- Divisor-counting function `tau(a) = #{d | 1 <= d <= a, d | a}`. -/
private def tau (a : Nat) : Nat :=
  ((List.range a).filter (fun i => decide (a % (i + 1) = 0))).length

private def stripPow (n q fuel : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (0, n)
  | fuel' + 1 =>
    if q ≤ 1 then (0, n)
    else if n % q = 0 then
      let (e, m) := stripPow (n / q) q fuel'
      (e + 1, m)
    else (0, n)

private theorem stripPow_spec (n q fuel : Nat) (hq : 2 ≤ q) (hn : 1 ≤ n) (hf : n ≤ fuel) :
    let (e, m) := stripPow n q fuel
    n = q ^ e * m ∧ 1 ≤ m ∧ ¬ (q ∣ m) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel' ih =>
    unfold stripPow
    rw [if_neg (by omega)]
    by_cases hmod : n % q = 0
    · rw [if_pos hmod]
      have hdiv_pos : 1 ≤ n / q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)) (by omega)
      have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (n / q) hdiv_pos (by omega)
      generalize hsp : stripPow (n / q) q fuel' = res at hrec ⊢
      rcases res with ⟨e, m⟩
      rcases hrec with ⟨heq, hm1, hnd⟩
      refine ⟨?_, hm1, hnd⟩
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [Nat.pow_succ, Nat.mul_comm (q ^ e) q, Nat.mul_assoc, ← heq, hmul]
    · rw [if_neg hmod]
      exact ⟨by simp, hn, fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩

private def smallestPrimeFactorAux (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if d * d > n then n
    else if n % d = 0 then d else smallestPrimeFactorAux n (d + 1) fuel'

private def smallestPrimeFactor (n : Nat) : Nat :=
  smallestPrimeFactorAux n 2 n

private theorem smallestPrimeFactorAux_spec (n d fuel : Nat)
    (hd : 2 ≤ d) (hn : d ≤ n) (hf : n - d < fuel)
    (hmin : ∀ k, 2 ≤ k → k < d → ¬ (k ∣ n)) :
    let q := smallestPrimeFactorAux n d fuel
    IsPrime q ∧ q ∣ n ∧ d ≤ q := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel' ih =>
    unfold smallestPrimeFactorAux
    by_cases hgt : d * d > n
    · rw [if_pos hgt]
      refine ⟨⟨by omega, ?_⟩, Nat.dvd_refl n, hn⟩
      intro k hkn
      by_cases hk0 : k = 0
      · subst hk0; rcases hkn with ⟨t, ht⟩; omega
      by_cases hk1 : k = 1
      · exact Or.inl hk1
      by_cases hkn_eq : k = n
      · exact Or.inr hkn_eq
      rcases hkn with ⟨m, hm⟩
      have hm_ge2 : 2 ≤ m := by
        by_cases hm0 : m = 0
        · subst hm0; omega
        by_cases hm1 : m = 1
        · subst hm1; omega
        omega
      by_cases hkd : k < d
      · exact False.elim (hmin k (by omega) hkd ⟨m, hm⟩)
      · by_cases hmd : m < d
        · exact False.elim (hmin m hm_ge2 hmd ⟨k, by rw [Nat.mul_comm]; exact hm⟩)
        · have hkm : d * d ≤ k * m := Nat.mul_le_mul (by omega) (by omega)
          omega
    · rw [if_neg hgt]
      by_cases hmod : n % d = 0
      · rw [if_pos hmod]
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        refine ⟨⟨hd, ?_⟩, hdvd, Nat.le_refl d⟩
        intro k hkd
        by_cases hk0 : k = 0
        · subst hk0; rcases hkd with ⟨t, ht⟩; omega
        by_cases hk1 : k = 1
        · exact Or.inl hk1
        by_cases hkd_eq : k = d
        · exact Or.inr hkd_eq
        have hkle : k < d := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hkd) hkd_eq
        exact False.elim (hmin k (by omega) hkle (Nat.dvd_trans hkd hdvd))
      · rw [if_neg hmod]
        have hnd : ¬ (d ∣ n) := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
        have hd1 : d + 1 ≤ n := by
          by_cases heq : d = n
          · subst heq; exact False.elim (hnd (Nat.dvd_refl d))
          · omega
        have hrec := ih (d + 1) (by omega) hd1 (by omega) (fun k hk2 hklt => by
          by_cases hkd : k = d
          · subst hkd; exact hnd
          · exact hmin k hk2 (by omega))
        exact ⟨hrec.1, hrec.2.1, by omega⟩

private theorem smallestPrimeFactor_spec (n : Nat) (hn : 2 ≤ n) :
    IsPrime (smallestPrimeFactor n) ∧ smallestPrimeFactor n ∣ n := by
  have h := smallestPrimeFactorAux_spec n 2 n (by omega) hn (by omega) (fun k hk2 hklt => by omega)
  exact ⟨h.1, h.2.1⟩

private def omegaBound4Aux (n fuel : Nat) : Nat :=
  match fuel with
  | 0 => 1
  | fuel' + 1 =>
    if n ≤ 1 then 1
    else
      let q := smallestPrimeFactor n
      let (e, m) := stripPow n q n
      let fac := if q = 2 then (if e ≤ 1 then 1 else if e = 2 then 2 else 4) else 2
      fac * omegaBound4Aux m fuel'

private def omegaBound4 (n : Nat) : Nat :=
  omegaBound4Aux n n

private def twoPowOmegaAux (n fuel : Nat) : Nat :=
  match fuel with
  | 0 => 1
  | fuel' + 1 =>
    if n ≤ 1 then 1
    else
      let q := smallestPrimeFactor n
      let (_, m) := stripPow n q n
      2 * twoPowOmegaAux m fuel'

private def twoPowOmega (n : Nat) : Nat :=
  twoPowOmegaAux n n

private theorem quadSols_le_omegaBound4Aux (p : Nat) (hp : IsPrime p) (hp5 : 5 ≤ p) :
    ∀ (fuel a : Nat), 1 ≤ a → a ≤ fuel → a < p → quadSols a p ≤ omegaBound4Aux a fuel := by
  intro fuel
  induction fuel with
  | zero => intro a ha hf _; omega
  | succ fuel' ih =>
    intro a ha hf hap
    unfold omegaBound4Aux
    split
    · rename_i ha1
      have : a = 1 := by omega
      subst this
      unfold quadSols
      have : ((List.range 1).filter (fun x => decide ((x * x + p) % 1 = 0))).length ≤ 1 := by
        simpa using List.length_filter_le (fun x => decide ((x * x + p) % 1 = 0)) (List.range 1)
      exact this
    · rename_i ha2
      have ha_ge2 : 2 ≤ a := by omega
      let q := smallestPrimeFactor a
      change _ ≤ match stripPow a q a with | _ => _
      have ⟨hq_prime, hq_dvd⟩ := smallestPrimeFactor_spec a ha_ge2
      have hsp := stripPow_spec a q a hq_prime.1 ha (Nat.le_refl a)
      generalize hres : stripPow a q a = res at hsp ⊢
      rcases res with ⟨e, m⟩
      rcases hsp with ⟨ha_eq, hm1, hq_nd_m⟩
      have he1 : 1 ≤ e := by
        cases e with
        | zero =>
          simp at ha_eq
          subst ha_eq
          exact False.elim (hq_nd_m hq_dvd)
        | succ _ => omega
      have hqe_ge2 : 2 ≤ q ^ e := by
        calc 2 ≤ q := hq_prime.1
          _ = q ^ 1 := (Nat.pow_one q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right (Nat.le_trans (by omega) hq_prime.1) he1
      have hm_lt : m < a := by
        have : 2 * m ≤ q ^ e * m := Nat.mul_le_mul_right m hqe_ge2
        omega
      have hcop : Nat.Coprime (q ^ e) m := coprime_pow_left hq_prime hq_nd_m
      have hmul_le : quadSols a p ≤ quadSols (q ^ e) p * quadSols m p := by
        rw [ha_eq]
        exact quadSols_mul_le (Nat.pow_pos (Nat.lt_of_lt_of_le (by omega) hq_prime.1)) (by omega) hcop
      have hrec : quadSols m p ≤ omegaBound4Aux m fuel' := ih m hm1 (by omega) (by omega)
      have hq_lt_p : q < p := by
        have := Nat.le_of_dvd (by omega) hq_dvd
        omega
      have hq_nd_p : ¬ (q ∣ p) := isPrime_not_dvd_of_lt hp (by have := hq_prime.1; omega) hq_lt_p
      have hfac : quadSols (q ^ e) p ≤ (if q = 2 then (if e ≤ 1 then 1 else if e = 2 then 2 else 4) else 2) := by
        split
        · rename_i hq2
          rw [hq2]
          have hp_odd : p % 2 = 1 := by
            have h2nd : ¬ (2 ∣ p) := isPrime_not_dvd_of_lt hp (by omega) (by omega)
            have : p % 2 ≠ 0 := fun h => h2nd (Nat.dvd_of_mod_eq_zero h)
            omega
          exact quadSols_two_pow_le e p hp_odd
        · rename_i hqne2
          have hq_odd : q % 2 = 1 := by
            have h2nd : ¬ (2 ∣ q) := isPrime_not_dvd_of_lt hq_prime (by omega) (by have := hq_prime.1; omega)
            have : q % 2 ≠ 0 := fun h => h2nd (Nat.dvd_of_mod_eq_zero h)
            omega
          exact quadSols_odd_prime_pow_le hq_prime hq_odd he1 hq_nd_p
      exact Nat.le_trans hmul_le (Nat.mul_le_mul hfac hrec)

private theorem quadSols_le_omegaBound4 {p a : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (ha : 1 ≤ a) (hap : a < p) : quadSols a p ≤ omegaBound4 a :=
  quadSols_le_omegaBound4Aux p hp hp5 a a ha (Nat.le_refl a) hap

private theorem oddQuadSols_le_twoPowOmegaAux (p : Nat) (hp : IsPrime p) (hp3 : p % 4 = 3) :
    ∀ (fuel a : Nat), 1 ≤ a → a ≤ fuel → a < p → oddQuadSols a p ≤ twoPowOmegaAux a fuel := by
  intro fuel
  induction fuel with
  | zero => intro a ha hf _; omega
  | succ fuel' ih =>
    intro a ha hf hap
    unfold twoPowOmegaAux
    split
    · rename_i ha1
      have : a = 1 := by omega
      subst this
      unfold oddQuadSols
      have : ((List.range 1).filter (fun k => decide ((k * (k + 1) + (p + 1) / 4) % 1 = 0))).length ≤ 1 := by
        simpa using List.length_filter_le (fun k => decide ((k * (k + 1) + (p + 1) / 4) % 1 = 0)) (List.range 1)
      exact this
    · rename_i ha2
      have ha_ge2 : 2 ≤ a := by omega
      let q := smallestPrimeFactor a
      change _ ≤ match stripPow a q a with | _ => _
      have ⟨hq_prime, hq_dvd⟩ := smallestPrimeFactor_spec a ha_ge2
      have hsp := stripPow_spec a q a hq_prime.1 ha (Nat.le_refl a)
      generalize hres : stripPow a q a = res at hsp ⊢
      rcases res with ⟨e, m⟩
      rcases hsp with ⟨ha_eq, hm1, hq_nd_m⟩
      have he1 : 1 ≤ e := by
        cases e with
        | zero => simp at ha_eq; subst ha_eq; exact False.elim (hq_nd_m hq_dvd)
        | succ _ => omega
      have hqe_ge2 : 2 ≤ q ^ e := by
        calc 2 ≤ q := hq_prime.1
          _ = q ^ 1 := (Nat.pow_one q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right (Nat.le_trans (by omega) hq_prime.1) he1
      have hm_lt : m < a := by
        have : 2 * m ≤ q ^ e * m := Nat.mul_le_mul_right m hqe_ge2
        omega
      have hcop : Nat.Coprime (q ^ e) m := coprime_pow_left hq_prime hq_nd_m
      have hmul_le : oddQuadSols a p ≤ oddQuadSols (q ^ e) p * oddQuadSols m p := by
        rw [ha_eq]
        exact oddQuadSols_mul_le (Nat.pow_pos (Nat.lt_of_lt_of_le (by omega) hq_prime.1)) (by omega) hcop
      have hrec : oddQuadSols m p ≤ twoPowOmegaAux m fuel' := ih m hm1 (by omega) (by omega)
      have hq_lt_p : q < p := by
        have := Nat.le_of_dvd (by omega) hq_dvd
        omega
      have hq_nd_p : ¬ (q ∣ p) := isPrime_not_dvd_of_lt hp (by have := hq_prime.1; omega) hq_lt_p
      have hfac : oddQuadSols (q ^ e) p ≤ 2 := oddQuadSols_prime_pow_le hq_prime he1 hp3 hq_nd_p
      exact Nat.le_trans hmul_le (Nat.mul_le_mul hfac hrec)

private theorem oddQuadSols_le_twoPowOmega {p a : Nat} (hp : IsPrime p) (hp3 : p % 4 = 3)
    (ha : 1 ≤ a) (hap : a < p) : oddQuadSols a p ≤ twoPowOmega a :=
  oddQuadSols_le_twoPowOmegaAux p hp hp3 a a ha (Nat.le_refl a) hap

-- Multiplicativity of tau and comparison omegaBound4 a <= tau a, twoPowOmega a <= tau a

private theorem tau_mul_ge {m n : Nat} (_hm : 1 ≤ m) (_hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    tau m * tau n ≤ tau (m * n) := by
  unfold tau
  rw [← listProd_length]
  let f : Nat × Nat → Nat := fun (i, j) => (i + 1) * (j + 1) - 1
  apply length_le_of_nodup_inj _ _ f
  · -- nodup of listProd of two nodup lists
    have hnd_prod : ∀ {α β : Type} (l1 : List α) (l2 : List β),
        l1.Nodup → l2.Nodup → (listProd l1 l2).Nodup := by
      intro α β l1 l2 h1 h2
      induction l1 with
      | nil => simp [listProd]
      | cons a as ih =>
        rw [List.nodup_cons] at h1
        simp only [listProd, List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨?_, ih h1.2, ?_⟩
        · have hmap_nd : ∀ (l : List β), l.Nodup → (l.map (fun b => (a, b))).Nodup := by
            intro l hl
            induction l with
            | nil => simp
            | cons b bs ihb =>
              rw [List.nodup_cons] at hl
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_, ihb hl.2⟩
              rw [List.mem_map] at hmem
              rcases hmem with ⟨b', hb', heq⟩
              exact hl.1 ((Prod.mk.inj heq).2 ▸ hb')
          exact hmap_nd l2 h2
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx
          rcases hx with ⟨b, _, rfl⟩
          change (a, b) ∈ listProd as l2 at hy
          rw [mem_listProd] at hy
          exact h1.1 hy.1
    exact hnd_prod _ _ (List.nodup_range.filter _) (List.nodup_range.filter _)
  · intro x hx
    rcases x with ⟨i, j⟩
    rw [mem_listProd, List.mem_filter, List.mem_filter, List.mem_range, List.mem_range,
        decide_eq_true_eq, decide_eq_true_eq] at hx
    rcases hx with ⟨⟨hi, hdm⟩, ⟨hj, hdn⟩⟩
    have hdm' : (i + 1) ∣ m := Nat.dvd_of_mod_eq_zero hdm
    have hdn' : (j + 1) ∣ n := Nat.dvd_of_mod_eq_zero hdn
    have hpos : 1 ≤ (i + 1) * (j + 1) := Nat.mul_pos (by omega) (by omega)
    have hle : (i + 1) * (j + 1) ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by show (i + 1) * (j + 1) - 1 < m * n; omega, ?_⟩
    have hsucc : (i + 1) * (j + 1) - 1 + 1 = (i + 1) * (j + 1) := by omega
    rw [hsucc]
    exact Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul hdm' hdn')
  · intro x y hx hy heq
    rcases x with ⟨i1, j1⟩
    rcases y with ⟨i2, j2⟩
    rw [mem_listProd, List.mem_filter, List.mem_filter, List.mem_range, List.mem_range,
        decide_eq_true_eq, decide_eq_true_eq] at hx hy
    have hprod_eq : (i1 + 1) * (j1 + 1) = (i2 + 1) * (j2 + 1) := by
      have h1 : 1 ≤ (i1 + 1) * (j1 + 1) := Nat.mul_pos (by omega) (by omega)
      have h2 : 1 ≤ (i2 + 1) * (j2 + 1) := Nat.mul_pos (by omega) (by omega)
      show (i1 + 1) * (j1 + 1) = (i2 + 1) * (j2 + 1)
      have : (i1 + 1) * (j1 + 1) - 1 = (i2 + 1) * (j2 + 1) - 1 := heq
      omega
    have hcop1 : Nat.Coprime (i1 + 1) (j2 + 1) :=
      hcop.coprime_dvd_left (Nat.dvd_of_mod_eq_zero hx.1.2) |>.coprime_dvd_right (Nat.dvd_of_mod_eq_zero hy.2.2)
    have hcop2 : Nat.Coprime (i2 + 1) (j1 + 1) :=
      hcop.coprime_dvd_left (Nat.dvd_of_mod_eq_zero hy.1.2) |>.coprime_dvd_right (Nat.dvd_of_mod_eq_zero hx.2.2)
    have hd1 : (i1 + 1) ∣ (i2 + 1) := hcop1.dvd_of_dvd_mul_right ⟨j1 + 1, hprod_eq.symm⟩
    have hd2 : (i2 + 1) ∣ (i1 + 1) := hcop2.dvd_of_dvd_mul_right ⟨j2 + 1, hprod_eq⟩
    have hi_eq : i1 + 1 = i2 + 1 := Nat.dvd_antisymm hd1 hd2
    have hj_eq : j1 + 1 = j2 + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < i1 + 1) (by rw [← hi_eq] at hprod_eq; exact hprod_eq)
    have hi : i1 = i2 := by omega
    have hj : j1 = j2 := by omega
    rw [hi, hj]

private theorem tau_prime_pow_ge {q e : Nat} (hq : IsPrime q) : e + 1 ≤ tau (q ^ e) := by
  unfold tau
  have hq2 : 2 ≤ q := hq.1
  let f : Nat → Nat := fun j => q ^ j - 1
  have hlen : (List.range (e + 1)).length ≤ ((List.range (q ^ e)).filter (fun i => decide (q ^ e % (i + 1) = 0))).length := by
    apply length_le_of_nodup_inj (List.range (e + 1)) _ f List.nodup_range
    · intro j hj
      have hjle : j ≤ e := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
      have hpos : 1 ≤ q ^ j := Nat.pow_pos (by omega)
      have hle : q ^ j ≤ q ^ e := Nat.pow_le_pow_right (by omega) hjle
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨by show q ^ j - 1 < q ^ e; omega, ?_⟩
      have hsucc : q ^ j - 1 + 1 = q ^ j := by omega
      rw [hsucc]
      apply Nat.mod_eq_zero_of_dvd
      refine ⟨q ^ (e - j), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le hjle]
    · intro j1 j2 hj1 hj2 heq
      have h1 : 1 ≤ q ^ j1 := Nat.pow_pos (by omega)
      have h2 : 1 ≤ q ^ j2 := Nat.pow_pos (by omega)
      have hpow_eq : q ^ j1 = q ^ j2 := by
        have : q ^ j1 - 1 = q ^ j2 - 1 := heq
        omega
      by_cases hlt : j1 < j2
      · have : q ^ j1 < q ^ j2 := Nat.pow_lt_pow_right (by omega) hlt
        omega
      · by_cases hgt : j2 < j1
        · have : q ^ j2 < q ^ j1 := Nat.pow_lt_pow_right (by omega) hgt
          omega
        · omega
  simpa using hlen

private theorem omegaBound4Aux_le_tau :
    ∀ (fuel a : Nat), 1 ≤ a → a ≤ fuel → omegaBound4Aux a fuel ≤ tau a := by
  intro fuel
  induction fuel with
  | zero => intro a ha hf; omega
  | succ fuel' ih =>
    intro a ha hf
    unfold omegaBound4Aux
    split
    · rename_i ha1
      have : a = 1 := by omega
      subst this; decide
    · rename_i ha2
      have ha_ge2 : 2 ≤ a := by omega
      let q := smallestPrimeFactor a
      change (match stripPow a q a with | _ => _) ≤ tau a
      have ⟨hq_prime, hq_dvd⟩ := smallestPrimeFactor_spec a ha_ge2
      have hsp := stripPow_spec a q a hq_prime.1 ha (Nat.le_refl a)
      generalize hres : stripPow a q a = res at hsp ⊢
      rcases res with ⟨e, m⟩
      rcases hsp with ⟨ha_eq, hm1, hq_nd_m⟩
      have he1 : 1 ≤ e := by
        cases e with
        | zero => simp at ha_eq; subst ha_eq; exact False.elim (hq_nd_m hq_dvd)
        | succ _ => omega
      have hqe_ge2 : 2 ≤ q ^ e := by
        calc 2 ≤ q := hq_prime.1
          _ = q ^ 1 := (Nat.pow_one q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right (Nat.le_trans (by omega) hq_prime.1) he1
      have hm_lt : m < a := by
        have : 2 * m ≤ q ^ e * m := Nat.mul_le_mul_right m hqe_ge2
        omega
      have hrec : omegaBound4Aux m fuel' ≤ tau m := ih m hm1 (by omega)
      have hfac_le : (if q = 2 then (if e ≤ 1 then 1 else if e = 2 then 2 else 4) else 2) ≤ e + 1 := by
        by_cases h1 : q = 2
        · rw [if_pos h1]; by_cases h2 : e ≤ 1
          · rw [if_pos h2]; omega
          · rw [if_neg h2]; by_cases h3 : e = 2
            · rw [if_pos h3]; omega
            · rw [if_neg h3]; omega
        · rw [if_neg h1]; omega
      have hqe_tau : e + 1 ≤ tau (q ^ e) := tau_prime_pow_ge hq_prime
      have hcop : Nat.Coprime (q ^ e) m := coprime_pow_left hq_prime hq_nd_m
      have hmul_tau : tau (q ^ e) * tau m ≤ tau a := by
        rw [ha_eq]; exact tau_mul_ge (Nat.pow_pos (Nat.lt_of_lt_of_le (by omega) hq_prime.1)) hm1 hcop
      exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hfac_le hqe_tau) hrec) hmul_tau

private theorem twoPowOmegaAux_le_tau :
    ∀ (fuel a : Nat), 1 ≤ a → a ≤ fuel → twoPowOmegaAux a fuel ≤ tau a := by
  intro fuel
  induction fuel with
  | zero => intro a ha hf; omega
  | succ fuel' ih =>
    intro a ha hf
    unfold twoPowOmegaAux
    split
    · rename_i ha1
      have : a = 1 := by omega
      subst this; decide
    · rename_i ha2
      have ha_ge2 : 2 ≤ a := by omega
      let q := smallestPrimeFactor a
      change (match stripPow a q a with | _ => _) ≤ tau a
      have ⟨hq_prime, hq_dvd⟩ := smallestPrimeFactor_spec a ha_ge2
      have hsp := stripPow_spec a q a hq_prime.1 ha (Nat.le_refl a)
      generalize hres : stripPow a q a = res at hsp ⊢
      rcases res with ⟨e, m⟩
      rcases hsp with ⟨ha_eq, hm1, hq_nd_m⟩
      have he1 : 1 ≤ e := by
        cases e with
        | zero => simp at ha_eq; subst ha_eq; exact False.elim (hq_nd_m hq_dvd)
        | succ _ => omega
      have hqe_ge2 : 2 ≤ q ^ e := by
        calc 2 ≤ q := hq_prime.1
          _ = q ^ 1 := (Nat.pow_one q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right (Nat.le_trans (by omega) hq_prime.1) he1
      have hm_lt : m < a := by
        have : 2 * m ≤ q ^ e * m := Nat.mul_le_mul_right m hqe_ge2
        omega
      have hrec : twoPowOmegaAux m fuel' ≤ tau m := ih m hm1 (by omega)
      have hqe_tau : 2 ≤ tau (q ^ e) := Nat.le_trans (by omega) (tau_prime_pow_ge hq_prime)
      have hcop : Nat.Coprime (q ^ e) m := coprime_pow_left hq_prime hq_nd_m
      have hmul_tau : tau (q ^ e) * tau m ≤ tau a := by
        rw [ha_eq]; exact tau_mul_ge (Nat.pow_pos (Nat.lt_of_lt_of_le (by omega) hq_prime.1)) hm1 hcop
      exact Nat.le_trans (Nat.mul_le_mul hqe_tau hrec) hmul_tau

-- ============================================================================
-- Section 7: Dyadic Divisor Sum Bound & Universal Bound g(X_0(p)^+) >= 2
-- ============================================================================

private def sumTau (M : Nat) : Nat :=
  listSumNat ((List.range M).map (fun i => tau (i + 1)))

private def sumDivFloor (M K : Nat) : Nat :=
  listSumNat ((List.range K).map (fun j => M / (j + 1)))

private theorem sumTau_eq_sumDivFloor (M : Nat) : sumTau M = sumDivFloor M M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    unfold sumTau sumDivFloor at *
    rw [List.range_succ, List.map_append, listSumNat_append, ih]
    -- Show sumDivFloor (M+1) (M+1) = sumDivFloor M M + tau (M+1)
    have hstep : ∀ K, K ≤ M →
        listSumNat ((List.range K).map (fun j => (M + 1) / (j + 1))) =
        listSumNat ((List.range K).map (fun j => M / (j + 1))) +
        ((List.range K).filter (fun j => decide ((M + 1) % (j + 1) = 0))).length := by
      intro K hK
      induction K with
      | zero => rfl
      | succ K ihK =>
        rw [List.range_succ, List.map_append, List.map_append, List.filter_append,
            listSumNat_append, listSumNat_append, List.length_append, ihK (by omega)]
        simp only [List.map_cons, List.map_nil, listSumNat, List.foldl_cons,
                   List.foldl_nil, Nat.zero_add, List.filter_cons, List.filter_nil]
        by_cases hdiv : (M + 1) % (K + 1) = 0
        · rw [decide_eq_true hdiv]
          simp only [ite_true, List.length_cons, List.length_nil]
          have hq : (M + 1) / (K + 1) = M / (K + 1) + 1 := by
            have h1 : (K + 1) * ((M + 1) / (K + 1)) = M + 1 :=
              Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
            have h2 := Nat.div_add_mod M (K + 1)
            have h3 := Nat.mod_lt M (by omega : 0 < K + 1)
            have h4 : (K + 1) * (M / (K + 1)) ≤ M := by omega
            have h5 : M < (K + 1) * (M / (K + 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            have h6 : (M + 1) / (K + 1) ≤ M / (K + 1) + 1 := by
              by_cases hgt : M / (K + 1) + 2 ≤ (M + 1) / (K + 1)
              · have : (K + 1) * (M / (K + 1) + 2) ≤ (K + 1) * ((M + 1) / (K + 1)) :=
                  Nat.mul_le_mul_left _ hgt
                rw [Nat.mul_add] at this; omega
              · omega
            have h7 : M / (K + 1) + 1 ≤ (M + 1) / (K + 1) := by
              by_cases hle : (M + 1) / (K + 1) ≤ M / (K + 1)
              · have : (K + 1) * ((M + 1) / (K + 1)) ≤ (K + 1) * (M / (K + 1)) :=
                  Nat.mul_le_mul_left _ hle
                omega
              · omega
            omega
          omega
        · rw [decide_eq_false hdiv]
          simp only [Bool.false_eq_true, ite_false, List.length_nil]
          have hq : (M + 1) / (K + 1) = M / (K + 1) := by
            have h1 := Nat.div_add_mod (M + 1) (K + 1)
            have h2 := Nat.div_add_mod M (K + 1)
            have h3 := Nat.mod_lt M (by omega : 0 < K + 1)
            have h4 := Nat.mod_lt (M + 1) (by omega : 0 < K + 1)
            have h5 : (M + 1) / (K + 1) ≤ M / (K + 1) := by
              by_cases hgt : M / (K + 1) + 1 ≤ (M + 1) / (K + 1)
              · have : (K + 1) * (M / (K + 1) + 1) ≤ (K + 1) * ((M + 1) / (K + 1)) :=
                  Nat.mul_le_mul_left _ hgt
                rw [Nat.mul_add, Nat.mul_one] at this
                have hlt : (M + 1) % (K + 1) ≥ 1 := by omega
                omega
              · omega
            have h6 : M / (K + 1) ≤ (M + 1) / (K + 1) := Nat.div_le_div_right (by omega)
            omega
          omega
    have hM := hstep M (Nat.le_refl M)
    rw [List.map_append, listSumNat_append, hM]
    simp only [List.map_cons, List.map_nil, listSumNat, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    unfold tau
    rw [List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil, Nat.mod_self, decide_true,
               ite_true, List.length_cons, List.length_nil,
               Nat.div_self (by omega : 0 < M + 1)]
    omega

private theorem sumDivFloor_pow2_le (M L : Nat) : sumDivFloor M (2 ^ L - 1) ≤ L * M := by
  induction L with
  | zero => simp [sumDivFloor, listSumNat]
  | succ L ih =>
    -- Split [0, 2^(L+1)-1) into [0, 2^L - 1) and [2^L - 1, 2^(L+1) - 1) of length 2^L
    have hlen : 2 ^ (L + 1) - 1 = (2 ^ L - 1) + 2 ^ L := by
      rw [Nat.pow_succ]; have : 1 ≤ 2 ^ L := Nat.pow_pos (by omega); omega
    have hsplit : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (fun t => a + t) := by
      intro a b
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [Nat.add_succ, List.range_succ, List.range_succ, List.map_append, ← List.append_assoc, ihb]
        simp
    unfold sumDivFloor at ih ⊢
    rw [hlen, hsplit, List.map_append, listSumNat_append, List.map_map]
    have hblock : listSumNat ((List.range (2 ^ L)).map (fun t => M / (2 ^ L - 1 + t + 1))) ≤ M := by
      have hterm : ∀ t, t ∈ List.range (2 ^ L) → M / (2 ^ L - 1 + t + 1) ≤ M / 2 ^ L := by
        intro t _
        have hpos : 1 ≤ 2 ^ L := Nat.pow_pos (by omega)
        exact Nat.div_le_div_left (by omega) (by omega)
      have h1 := listSumNat_map_le (List.range (2 ^ L))
        (fun t => M / (2 ^ L - 1 + t + 1)) (fun _ => M / 2 ^ L) hterm
      have hconst : ∀ n c, listSumNat ((List.range n).map (fun _ => c)) = n * c := by
        intro n c
        induction n with
        | zero => simp [listSumNat]
        | succ n ihn =>
          rw [List.range_succ, List.map_append, listSumNat_append, ihn]
          simp [listSumNat, Nat.add_mul]
      rw [hconst] at h1
      exact Nat.le_trans h1 (Nat.mul_div_le M (2 ^ L))
    have h1 : listSumNat ((List.range (2 ^ L)).map ((fun j => M / (j + 1)) ∘ fun t => 2 ^ L - 1 + t)) ≤ M :=
      hblock
    rw [Nat.succ_mul]
    omega

private theorem sumTau_le_of_lt_pow2 {M L : Nat} (h : M < 2 ^ L) : sumTau M ≤ L * M := by
  rw [sumTau_eq_sumDivFloor]
  have hle : M ≤ 2 ^ L - 1 := by omega
  have hmono : sumDivFloor M M ≤ sumDivFloor M (2 ^ L - 1) :=
    listSumNat_range_mono (fun j => M / (j + 1)) hle
  exact Nat.le_trans hmono (sumDivFloor_pow2_le M L)

private def sumOmega4 (M : Nat) : Nat :=
  listSumNat ((List.range M).map (fun i => omegaBound4 (i + 1)))

private def sumTwoPowOmega (M : Nat) : Nat :=
  listSumNat ((List.range M).map (fun i => twoPowOmega (i + 1)))

private theorem classNumber_four_mul_le_sumOmega4 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    classNumber (4 * p) ≤ sumOmega4 (Nat.sqrt (4 * p / 3)) := by
  unfold classNumber sumOmega4
  apply listSumNat_map_le
  intro i hi
  have hilt : i < Nat.sqrt (4 * p / 3) := List.mem_range.mp hi
  have ha1 : 1 ≤ i + 1 := by omega
  have hap : i + 1 < p := by
    have hsq : (i + 1) * (i + 1) ≤ 4 * p / 3 := nat_sq_le_of_le_sqrt (by omega)
    by_cases hge : p ≤ i + 1
    · have : p * p ≤ (i + 1) * (i + 1) := Nat.mul_le_mul hge hge
      have : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp5
      omega
    · omega
  exact Nat.le_trans (reducedCountForA_four_mul_le p (i + 1) ha1)
    (quadSols_le_omegaBound4 hp hp5 ha1 hap)

private theorem classNumber_odd_le_sumTwoPowOmega {p : Nat} (hp : IsPrime p) (_hp5 : 5 ≤ p) (hp3 : p % 4 = 3) :
    classNumber p ≤ sumTwoPowOmega (Nat.sqrt (p / 3)) := by
  unfold classNumber sumTwoPowOmega
  apply listSumNat_map_le
  intro i hi
  have hilt : i < Nat.sqrt (p / 3) := List.mem_range.mp hi
  have ha1 : 1 ≤ i + 1 := by omega
  have hap : i + 1 < p := by
    have hsq : (i + 1) * (i + 1) ≤ p / 3 := nat_sq_le_of_le_sqrt (by omega)
    have : i + 1 ≤ (i + 1) * (i + 1) := Nat.le_mul_self _
    omega
  exact Nat.le_trans (reducedCountForA_odd_le p (i + 1) ha1 hp3)
    (oddQuadSols_le_twoPowOmega hp hp3 ha1 hap)

private theorem fixedPointsWp_le_sumOmega {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    fixedPointsWp p ≤ sumOmega4 (Nat.sqrt (4 * p / 3)) + sumTwoPowOmega (Nat.sqrt (p / 3)) := by
  unfold fixedPointsWp
  rw [if_neg (by omega)]
  split
  · exact Nat.le_trans (classNumber_four_mul_le_sumOmega4 hp hp5) (Nat.le_add_right _ _)
  · rename_i hne1
    have hodd : p % 2 = 1 := by
      have hnd2 : ¬ (2 ∣ p) := isPrime_not_dvd_of_lt hp (by omega) (by omega)
      have : p % 2 ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
      omega
    have hp3 : p % 4 = 3 := by omega
    exact Nat.add_le_add (classNumber_four_mul_le_sumOmega4 hp hp5)
      (classNumber_odd_le_sumTwoPowOmega hp hp5 hp3)

private theorem fixedPointsWp_le_two_sumTau {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    fixedPointsWp p ≤ 2 * sumTau (Nat.sqrt (4 * p / 3)) := by
  have h1 := fixedPointsWp_le_sumOmega hp hp5
  have h2 : sumOmega4 (Nat.sqrt (4 * p / 3)) ≤ sumTau (Nat.sqrt (4 * p / 3)) := by
    unfold sumOmega4 sumTau
    exact listSumNat_map_le _ _ _ (fun i _ => omegaBound4Aux_le_tau (i + 1) (i + 1) (by omega) (Nat.le_refl _))
  have h3 : sumTwoPowOmega (Nat.sqrt (p / 3)) ≤ sumTau (Nat.sqrt (p / 3)) := by
    unfold sumTwoPowOmega sumTau
    exact listSumNat_map_le _ _ _ (fun i _ => twoPowOmegaAux_le_tau (i + 1) (i + 1) (by omega) (Nat.le_refl _))
  have h4 : sumTau (Nat.sqrt (p / 3)) ≤ sumTau (Nat.sqrt (4 * p / 3)) :=
    listSumNat_range_mono _ (nat_sqrt_mono (by omega))
  omega

private theorem genusX0Plus_ge_two_of_fixedPoints {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hF : 6 * fixedPointsWp p + 49 ≤ p) : 2 ≤ genusX0Plus p := by
  have hrh := part2_riemann_hurwitz.1 p hp hp5
  have hnu2 : nu2 p ≤ 2 := by unfold nu2; split <;> omega
  have hnu3 : nu3 p ≤ 2 := by unfold nu3; split <;> omega
  have hg : 12 * genusX0 p + 14 ≥ p + 1 := by omega
  unfold genusX0Plus
  rw [if_neg (by omega)]
  omega

private theorem pow2_ge_linear (L : Nat) (hL : 9 ≤ L) : 16 * L + 1 ≤ 2 ^ (L - 1) := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases h9 : L + 1 = 9
    · rw [h9]; decide
    · have hL9 : 9 ≤ L := by omega
      have hrec := ih hL9
      have hsub : L + 1 - 1 = (L - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega

private theorem exists_dyadic_bracket (M : Nat) (hM : 1 ≤ M) :
    ∃ L, 1 ≤ L ∧ 2 ^ (L - 1) ≤ M ∧ M < 2 ^ L := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases h1 : M = 1
    · exact ⟨1, by omega, by omega, by omega⟩
    · have hhalf : 1 ≤ M / 2 := by omega
      have hlt : M / 2 < M := Nat.div_lt_self (by omega) (by omega)
      rcases ih (M / 2) hlt hhalf with ⟨L', hL'1, hlo, hhi⟩
      refine ⟨L' + 1, by omega, ?_, ?_⟩
      · have hsub : L' + 1 - 1 = (L' - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        omega
      · rw [Nat.pow_succ]
        omega

private theorem genusX0Plus_ge_two_of_ge_9600 {p : Nat} (hp : IsPrime p) (hp9600 : 9600 ≤ p) :
    2 ≤ genusX0Plus p := by
  apply genusX0Plus_ge_two_of_fixedPoints hp (by omega)
  let M := Nat.sqrt (4 * p / 3)
  have hM_sq : M * M ≤ 4 * p / 3 := Nat.sqrt_le _
  have h3M2 : 3 * (M * M) ≤ 4 * p := by omega
  have hM_ge : 113 ≤ M := nat_le_sqrt_of_sq_le (by omega)
  have hF : fixedPointsWp p ≤ 2 * sumTau M := fixedPointsWp_le_two_sumTau hp (by omega)
  by_cases hM128 : M < 128
  · have hst : sumTau M ≤ 7 * M := sumTau_le_of_lt_pow2 (M := M) (L := 7) (by omega)
    have h4 : 4 * (6 * (2 * (7 * M)) + 49) ≤ 3 * (M * M) := by
      have : 113 * M ≤ M * M := Nat.mul_le_mul_right M hM_ge
      omega
    omega
  · by_cases hMeq128 : M = 128
    · have hst127 : sumTau 127 ≤ 7 * 127 := sumTau_le_of_lt_pow2 (M := 127) (L := 7) (by omega)
      have htau128 : tau 128 ≤ 128 := by
        unfold tau
        exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl 128)
      have hst128 : sumTau 128 = sumTau 127 + tau 128 := by
        unfold sumTau
        rw [List.range_succ, List.map_append, listSumNat_append]
        simp [listSumNat]
      rw [hMeq128] at hF h3M2
      omega
    · by_cases hM256 : M < 256
      · have hst : sumTau M ≤ 8 * M := sumTau_le_of_lt_pow2 (M := M) (L := 8) (by omega)
        have h4 : 4 * (6 * (2 * (8 * M)) + 49) ≤ 3 * (M * M) := by
          have : 129 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
          omega
        omega
      · rcases exists_dyadic_bracket M (by omega) with ⟨L, hL1, hlo, hhi⟩
        have hL9 : 9 ≤ L := by
          by_cases hL8 : L ≤ 8
          · have : 2 ^ L ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hL8
            omega
          · omega
        have hlin := pow2_ge_linear L hL9
        have hst : sumTau M ≤ L * M := sumTau_le_of_lt_pow2 hhi
        have h16M : (16 * L + 1) * M ≤ M * M := Nat.mul_le_mul_right M (Nat.le_trans hlin hlo)
        have hmul_exp : (16 * L + 1) * M = 16 * (L * M) + M := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        rw [hmul_exp] at h16M
        omega

private theorem genusX0Plus_ge_two_mid_range {p : Nat} (hp : IsPrime p)
    (hlo : 836 ≤ p) (hhi : p < 9600) : 2 ≤ genusX0Plus p := by
  apply genusX0Plus_ge_two_of_fixedPoints hp (by omega)
  have hstep : ∀ (lo hi M4 M1 : Nat),
      lo ≤ p → p < hi →
      4 * (hi - 1) / 3 < (M4 + 1) * (M4 + 1) →
      (hi - 1) / 3 < (M1 + 1) * (M1 + 1) →
      6 * (sumOmega4 M4 + sumTwoPowOmega M1) + 49 ≤ lo →
      6 * fixedPointsWp p + 49 ≤ p := by
    intro lo hi M4 M1 hpl hph hM4 hM1 hB
    have hF := fixedPointsWp_le_sumOmega hp (by omega)
    have hsq4 : Nat.sqrt (4 * p / 3) ≤ M4 := nat_sqrt_le_of_lt_sq (by omega)
    have hsq1 : Nat.sqrt (p / 3) ≤ M1 := nat_sqrt_le_of_lt_sq (by omega)
    have hm4 : sumOmega4 (Nat.sqrt (4 * p / 3)) ≤ sumOmega4 M4 :=
      listSumNat_range_mono _ hsq4
    have hm1 : sumTwoPowOmega (Nat.sqrt (p / 3)) ≤ sumTwoPowOmega M1 :=
      listSumNat_range_mono _ hsq1
    omega
  have hsum113 : sumOmega4 113 =
      sumOmega4 57 + listSumNat ((List.range 56).map (fun i => omegaBound4 (i + 58))) := by
    unfold sumOmega4
    have hsplit : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (fun t => a + t) := by
      intro a b
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [Nat.add_succ, List.range_succ, List.range_succ, List.map_append, ← List.append_assoc, ihb]
        simp
    have h113 : (113 : Nat) = 57 + 56 := rfl
    rw [h113, hsplit 57 56, List.map_append, listSumNat_append, List.map_map]
    have hmap : (List.range 56).map ((fun i => omegaBound4 (i + 1)) ∘ fun t => 57 + t) =
        (List.range 56).map (fun i => omegaBound4 (i + 58)) := by
      apply List.map_congr_left
      intro x _
      show omegaBound4 (57 + x + 1) = omegaBound4 (x + 58)
      have : 57 + x + 1 = x + 58 := by omega
      rw [this]
    rw [hmap]
  by_cases h1 : 3476 ≤ p
  · exact hstep 3476 9600 113 56 h1 hhi (by decide) (by decide) (by rw [hsum113]; decide)
  by_cases h2 : 1940 ≤ p
  · exact hstep 1940 3476 68 34 h2 (by omega) (by decide) (by decide) (by decide)
  by_cases h3 : 1352 ≤ p
  · exact hstep 1352 1940 50 25 h3 (by omega) (by decide) (by decide) (by decide)
  by_cases h4 : 1124 ≤ p
  · exact hstep 1124 1352 42 21 h4 (by omega) (by decide) (by decide) (by decide)
  by_cases h5 : 968 ≤ p
  · exact hstep 968 1124 38 19 h5 (by omega) (by decide) (by decide) (by decide)
  by_cases h6 : 884 ≤ p
  · exact hstep 884 968 35 17 h6 (by omega) (by decide) (by decide) (by decide)
  by_cases h7 : 860 ≤ p
  · exact hstep 860 884 34 17 h7 (by omega) (by decide) (by decide) (by decide)
  exact hstep 836 860 33 16 hlo (by omega) (by decide) (by decide) (by decide)

private def fastQuadBound (p : Nat) : Nat :=
  let s4 := listSumNat ((List.range (isqrtFast (4 * p / 3))).map (fun i => quadSols (i + 1) p))
  if p % 4 = 1 then s4
  else s4 + listSumNat ((List.range (isqrtFast (p / 3))).map (fun i => oddQuadSols (i + 1) p))

private theorem fixedPointsWp_le_fastQuadBound {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hhi : p < 500000) :
    fixedPointsWp p ≤ fastQuadBound p := by
  unfold fixedPointsWp fastQuadBound classNumber
  rw [if_neg (by omega), isqrtFast_eq_sqrt (4 * p / 3) (by omega), isqrtFast_eq_sqrt (p / 3) (by omega)]
  split
  · exact listSumNat_map_le _ _ _ (fun i _ => reducedCountForA_four_mul_le p (i + 1) (by omega))
  · rename_i hne1
    have hnd2 : ¬ (2 ∣ p) := isPrime_not_dvd_of_lt hp (by omega) (by omega)
    have hp3 : p % 4 = 3 := by
      have : p % 2 ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
      omega
    exact Nat.add_le_add
      (listSumNat_map_le _ _ _ (fun i _ => reducedCountForA_four_mul_le p (i + 1) (by omega)))
      (listSumNat_map_le _ _ _ (fun i _ => reducedCountForA_odd_le p (i + 1) (by omega) hp3))

private def hardMidPrimes : List Nat :=
  [139, 151, 167, 179, 191, 199, 239, 251, 263, 311, 359, 431, 479]

private def allRangeBin (chk : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, a, b => if a < b then chk a else true
  | f' + 1, a, b =>
    if b ≤ a then true
    else if b = a + 1 then chk a
    else
      let m := (a + b) / 2
      allRangeBin chk f' a m && allRangeBin chk f' m b

private theorem allRangeBin_spec (chk : Nat → Bool) :
    ∀ (fuel lo hi : Nat), hi - lo ≤ 2 ^ fuel →
      allRangeBin chk fuel lo hi = true →
      ∀ q, lo ≤ q → q < hi → chk q = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hgap hgo q hqlo hqhi
    have hqeq : q = lo := by omega
    subst hqeq
    unfold allRangeBin at hgo
    rw [if_pos hqhi] at hgo
    exact hgo
  | succ f' ih =>
    intro lo hi hgap hgo q hqlo hqhi
    unfold allRangeBin at hgo
    rw [if_neg (by omega)] at hgo
    by_cases h1 : hi = lo + 1
    · rw [if_pos h1] at hgo
      have : q = lo := by omega
      subst this; exact hgo
    · rw [if_neg h1] at hgo
      dsimp only at hgo
      have hpow : 2 ^ (f' + 1) = 2 * 2 ^ f' := by rw [Nat.pow_succ, Nat.mul_comm]
      have hand := Bool.and_eq_true_iff.mp hgo
      by_cases hltm : q < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) (by omega) hand.1 q hqlo hltm
      · exact ih ((lo + hi) / 2) hi (by omega) hand.2 q (by omega) hqhi

private theorem genusX0Plus_ge_two_low_range {p : Nat} (hp : IsPrime p)
    (hlo : 131 < p) (hhi : p < 836) : 2 ≤ genusX0Plus p := by
  have hhard : hardMidPrimes.all (fun q => decide (2 ≤ genusX0PlusFast q)) = true := by decide
  by_cases hmem : p ∈ hardMidPrimes
  · rw [← genusX0PlusFast_eq p (by omega)]
    exact of_decide_eq_true (List.all_eq_true.mp hhard p hmem)
  · let chk : Nat → Bool := fun q =>
      if isPrimeBool q && !(q ∈ hardMidPrimes) then
        decide (fastQuadBound q + 6 ≤ 2 * genusX0 q)
      else true
    have hfast : allRangeBin chk 10 132 836 = true := by decide
    have hchk_p := allRangeBin_spec chk 10 132 836 (by decide) hfast p (by omega) hhi
    have hpb : isPrimeBool p = true := isPrimeBool_of_isPrime p hp
    have hnotmem : (!(p ∈ hardMidPrimes)) = true := by simp [hmem]
    have hbound : fastQuadBound p + 6 ≤ 2 * genusX0 p := by
      dsimp only [chk] at hchk_p
      rw [hpb, hnotmem] at hchk_p
      exact of_decide_eq_true hchk_p
    have hF := fixedPointsWp_le_fastQuadBound hp (by omega) (by omega)
    unfold genusX0Plus
    rw [if_neg (by omega)]
    omega

private theorem genusX0Plus_ge_two_of_gt_131 :
    ∀ p : Nat, IsPrime p → 131 < p → 2 ≤ genusX0Plus p := by
  intro p hp hgt
  by_cases h1 : p < 836
  · exact genusX0Plus_ge_two_low_range hp hgt h1
  · by_cases h2 : p < 9600
    · exact genusX0Plus_ge_two_mid_range hp (by omega) h2
    · exact genusX0Plus_ge_two_of_ge_9600 hp (by omega)

-- ============================================================================
-- Section 8: Part 4 & Part 5 — Complete Genus-0 and Genus-1 Classifications
-- ============================================================================

private theorem part4_ogg_genus0 :
    (∀ p : Nat, IsPrime p → (genusX0Plus p = 0 ↔ p ∈ oggGenus0Primes)) ∧
    (∀ p : Nat, IsPrime p → (p ∣ monsterOrder ↔ p ∈ oggGenus0Primes)) := by
  refine ⟨?_, ?_⟩
  · have hchk : (List.range 132).all (fun p =>
        if isPrimeBool p then
          decide (genusX0PlusFast p = 0) == decide (p ∈ oggGenus0Primes)
        else true) = true := by
      decide
    intro p hp
    by_cases hle : p ≤ 131
    · have hall := List.all_eq_true.mp hchk p (List.mem_range.mpr (by omega))
      rw [isPrimeBool_of_isPrime p hp] at hall
      rw [if_pos rfl] at hall
      have heq := beq_iff_eq.mp hall
      rw [← genusX0PlusFast_eq p (by omega)]
      constructor
      · intro h0
        have : decide (p ∈ oggGenus0Primes) = true := by rw [← heq, decide_eq_true h0]
        exact of_decide_eq_true this
      · intro hmem
        have : decide (genusX0PlusFast p = 0) = true := by rw [heq, decide_eq_true hmem]
        exact of_decide_eq_true this
    · have hge2 := genusX0Plus_ge_two_of_gt_131 p hp (by omega)
      have hnotmem : ¬ (p ∈ oggGenus0Primes) := by
        intro hm
        have hmax : oggGenus0Primes.all (fun q => decide (q ≤ 71)) = true := by decide
        have := of_decide_eq_true (List.all_eq_true.mp hmax p hm)
        omega
      constructor
      · intro h0; omega
      · intro hm; exact False.elim (hnotmem hm)
  · intro p hp
    constructor
    · intro hdvd
      unfold monsterOrder at hdvd
      have step : ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b := fun _ _ h => isPrime_dvd_mul hp h
      have hpow : ∀ q k, IsPrime q → p ∣ q ^ k → p = q := fun q k hq h => by
        have hq' := isPrime_dvd_pow hp h
        rcases hq.2 p hq' with h1 | h2
        · have := hp.1; omega
        · exact h2
      have hpr : ∀ q, IsPrime q → p ∣ q → p = q := fun q hq h => by
        rcases hq.2 p h with h1 | h2
        · have := hp.1; omega
        · exact h2
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨
          p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 41 ∨ p = 47 ∨ p = 59 ∨ p = 71 := by
        rcases step _ _ hdvd with h | h
        · rcases step _ _ h with h | h
          · rcases step _ _ h with h | h
            · rcases step _ _ h with h | h
              · rcases step _ _ h with h | h
                · rcases step _ _ h with h | h
                  · rcases step _ _ h with h | h
                    · rcases step _ _ h with h | h
                      · rcases step _ _ h with h | h
                        · rcases step _ _ h with h | h
                          · rcases step _ _ h with h | h
                            · rcases step _ _ h with h | h
                              · rcases step _ _ h with h | h
                                · rcases step _ _ h with h | h
                                  · exact Or.inl (hpow 2 46 (isPrime_of_bool 2 (by decide)) h)
                                  · exact Or.inr (Or.inl (hpow 3 20 (isPrime_of_bool 3 (by decide)) h))
                                · exact Or.inr (Or.inr (Or.inl (hpow 5 9 (isPrime_of_bool 5 (by decide)) h)))
                              · exact Or.inr (Or.inr (Or.inr (Or.inl (hpow 7 6 (isPrime_of_bool 7 (by decide)) h))))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpow 11 2 (isPrime_of_bool 11 (by decide)) h)))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpow 13 3 (isPrime_of_bool 13 (by decide)) h))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpr 17 (isPrime_of_bool 17 (by decide)) h)))))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpr 19 (isPrime_of_bool 19 (by decide)) h))))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpr 23 (isPrime_of_bool 23 (by decide)) h)))))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpr 29 (isPrime_of_bool 29 (by decide)) h))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpr 31 (isPrime_of_bool 31 (by decide)) h)))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpr 41 (isPrime_of_bool 41 (by decide)) h))))))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpr 47 (isPrime_of_bool 47 (by decide)) h)))))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpr 59 (isPrime_of_bool 59 (by decide)) h))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hpr 71 (isPrime_of_bool 71 (by decide)) h))))))))))))))
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    · intro hmem
      have hchk : oggGenus0Primes.all (fun q => decide (monsterOrder % q = 0)) = true := by decide
      exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.all_eq_true.mp hchk p hmem))

private theorem part5_genus1_classification :
    (∀ p : Nat, IsPrime p → (genusX0Plus p = 1 ↔ p ∈ genus1Primes)) ∧
    (∀ p : Nat, IsPrime p → 131 < p → 2 ≤ genusX0Plus p) ∧
    (∀ p : Nat, p ∈ genus1Primes → IsPrime p ∧ ¬ (p ∣ monsterOrder)) ∧
    genus1Primes.length = 9 := by
  refine ⟨?_, genusX0Plus_ge_two_of_gt_131, ?_, rfl⟩
  · have hchk : (List.range 132).all (fun p =>
        if isPrimeBool p then
          decide (genusX0PlusFast p = 1) == decide (p ∈ genus1Primes)
        else true) = true := by
      decide
    intro p hp
    by_cases hle : p ≤ 131
    · have hall := List.all_eq_true.mp hchk p (List.mem_range.mpr (by omega))
      rw [isPrimeBool_of_isPrime p hp] at hall
      rw [if_pos rfl] at hall
      have heq := beq_iff_eq.mp hall
      rw [← genusX0PlusFast_eq p (by omega)]
      constructor
      · intro h1
        have : decide (p ∈ genus1Primes) = true := by rw [← heq, decide_eq_true h1]
        exact of_decide_eq_true this
      · intro hmem
        have : decide (genusX0PlusFast p = 1) = true := by rw [heq, decide_eq_true hmem]
        exact of_decide_eq_true this
    · have hge2 := genusX0Plus_ge_two_of_gt_131 p hp (by omega)
      have hnotmem : ¬ (p ∈ genus1Primes) := by
        intro hm
        have hmax : genus1Primes.all (fun q => decide (q ≤ 131)) = true := by decide
        have := of_decide_eq_true (List.all_eq_true.mp hmax p hm)
        omega
      constructor
      · intro h1; omega
      · intro hm; exact False.elim (hnotmem hm)
  · have hchk : genus1Primes.all (fun q => isPrimeBool q && decide (monsterOrder % q ≠ 0)) = true := by
      decide
    intro p hp
    have hall := List.all_eq_true.mp hchk p hp
    simp only [Bool.and_eq_true] at hall
    refine ⟨isPrime_of_bool p hall.1, ?_⟩
    intro hdvd
    exact of_decide_eq_true hall.2 (Nat.mod_eq_zero_of_dvd hdvd)

-- ============================================================================
-- Section 9: Top-Level Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_430385.main :=
  ⟨part1_gamma0_atkin_lehner,
   part2_riemann_hurwitz,
   part3_reduced_forms,
   part4_ogg_genus0,
   part5_genus1_classification⟩
