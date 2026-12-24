import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.lean (via repo)

/-!
Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.
H4: closes [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (37, 1, false)] 55 3 (10 ^ 21)
via Cov 22425 (M = 51) lifted across 5, 13, 23, 37, q1..q3 using nodeOK + deep_noFail (62*NB <= u^2, 19*u <= 10*s) for D >= 51
and okB/chk3 across all prefix exponent tuples via expLoop for D in {2, 7, 10, 11, 12, 35}.
-/

namespace OddWeird470C363

def NB : ℕ := 10 ^ 21

def sigmaPE (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p ^ i

def sumDivs (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

def sumProp (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

theorem sigmaPE_zero (p : ℕ) : sigmaPE p 0 = 1 := by
  simp [sigmaPE]

theorem sigmaPE_succ (p e : ℕ) : sigmaPE p (e + 1) = sigmaPE p e + p ^ (e + 1) := by
  simp [sigmaPE, Finset.sum_range_succ]

theorem sigmaPE_succ_mul (p e : ℕ) : sigmaPE p (e + 1) = p * sigmaPE p e + 1 := by
  induction e with
  | zero => simp [sigmaPE, Finset.sum_range_succ]; ring
  | succ k ih =>
    calc sigmaPE p (k + 2)
        = sigmaPE p (k + 1) + p ^ (k + 2) := sigmaPE_succ p (k + 1)
      _ = (p * sigmaPE p k + 1) + p ^ (k + 2) := by rw [ih]
      _ = p * (sigmaPE p k + p ^ (k + 1)) + 1 := by ring
      _ = p * sigmaPE p (k + 1) + 1 := by rw [← sigmaPE_succ p k]

theorem pow_le_sigmaPE (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ k => rw [sigmaPE_succ]; omega

theorem sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => rw [sigmaPE_succ]; omega

theorem mul_sub_sigmaPE (q e : ℕ) (hq : 1 ≤ q) : (q - 1) * sigmaPE q e + 1 = q ^ (e + 1) := by
  cases q with
  | zero => omega
  | succ q' =>
    induction e with
    | zero => simp [sigmaPE]
    | succ k ih =>
      rw [sigmaPE_succ]
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hpow : (q' + 1) ^ (k + 2) = q' * (q' + 1) ^ (k + 1) + (q' + 1) ^ (k + 1) := by ring
      rw [hpow]
      linarith

theorem sumDivs_eq_sumProp_add (n : ℕ) : sumDivs n = sumProp n + n :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

theorem sumDivs_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : sumDivs (p ^ e) = sigmaPE p e := by
  rw [sumDivs, Nat.divisors_prime_pow hp e, Finset.sum_map]
  rfl

theorem sumDivs_mul_coprime {m k : ℕ} (hcop : m.Coprime k) :
    sumDivs (m * k) = sumDivs m * sumDivs k :=
  Nat.Coprime.sum_divisors_mul hcop

theorem sumDivs_mul_prime_pow {m p e : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    sumDivs (m * p ^ e) = sumDivs m * sigmaPE p e := by
  have hcop : m.Coprime (p ^ e) := ((hp.coprime_iff_not_dvd.2 hpm).symm).pow_right e
  rw [sumDivs_mul_coprime hcop, sumDivs_prime_pow hp e]

theorem sumDivs_mul_prime_le {M p : ℕ} (hM : 0 < M) (hp : p.Prime) :
    sumDivs (M * p) ≤ p * sumDivs M + sumDivs M := by
  have hsub : (M * p).divisors ⊆ M.divisors ∪ M.divisors.image (p * ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    by_cases hpd : p ∣ d
    · obtain ⟨k, rfl⟩ := hpd
      have hk : k ∣ M := (Nat.mul_dvd_mul_iff_left hp.pos).1 (by rw [mul_comm p M]; exact hd.1)
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Nat.mem_divisors.2 ⟨hk, hM.ne'⟩, rfl⟩)
    · have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.2 hpd).symm
      have hdM : d ∣ M := hcop.dvd_of_dvd_mul_right hd.1
      exact Finset.mem_union_left _ (Nat.mem_divisors.2 ⟨hdM, hM.ne'⟩)
  have hle1 : sumDivs (M * p) ≤ ∑ d ∈ M.divisors ∪ M.divisors.image (p * ·), d :=
    Finset.sum_le_sum_of_subset hsub
  have hinter : ∑ d ∈ M.divisors ∪ M.divisors.image (p * ·), d ≤
      (∑ d ∈ M.divisors, d) + ∑ d ∈ M.divisors.image (p * ·), d := by
    have h := Finset.sum_union_inter (s₁ := M.divisors) (s₂ := M.divisors.image (p * ·)) (f := id)
    dsimp at h
    omega
  have himg : ∑ d ∈ M.divisors.image (p * ·), d = p * sumDivs M := by
    rw [Finset.sum_image (by intro a _ b _ hab; exact mul_left_cancel₀ hp.ne_zero hab)]
    rw [← Finset.mul_sum]
    rfl
  rw [himg] at hinter
  have hsd : sumDivs M = ∑ d ∈ M.divisors, d := rfl
  omega

theorem sumProp_mul_prime_le {M p : ℕ} (hM : 0 < M) (hp : p.Prime) :
    sumProp (M * p) ≤ p * sumProp M + sumDivs M := by
  have h1 := sumDivs_mul_prime_le hM hp
  rw [sumDivs_eq_sumProp_add (M * p), sumDivs_eq_sumProp_add M] at h1
  have h2 : p * (sumProp M + M) + (sumProp M + M) = p * sumProp M + sumProp M + M + M * p := by ring
  rw [sumDivs_eq_sumProp_add M]
  omega

theorem propDiv_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  have hale : a ≤ b := Nat.le_of_dvd hb hab
  exact ⟨dvd_trans hd.1 hab, lt_of_lt_of_le hd.2 hale⟩

theorem sumProp_le_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) : sumProp a ≤ sumProp b :=
  Finset.sum_le_sum_of_subset (propDiv_subset_of_dvd hb hab)

theorem sumDivs_le_four_sumProp {M : ℕ} (h3M : 3 ∣ M) (h3lt : 3 < M) :
    sumDivs M ≤ 4 * sumProp M := by
  have h1 : 1 ∈ M.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 (by omega)
  have h2 : M / 3 ∈ M.properDivisors :=
    Nat.mem_properDivisors.2 ⟨Nat.div_dvd_of_dvd h3M, by omega⟩
  have hne : (1 : ℕ) ≠ M / 3 := by omega
  have hsub : ({1, M / 3} : Finset ℕ) ⊆ M.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum : 1 + M / 3 ≤ sumProp M := by
    have hs : ∑ x ∈ ({1, M / 3} : Finset ℕ), x ≤ ∑ x ∈ M.properDivisors, x :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hne] at hs
    exact hs
  have hmul : M = 3 * (M / 3) := (Nat.mul_div_cancel' h3M).symm
  rw [sumDivs_eq_sumProp_add M]
  omega

def Cov (N : ℕ) : Prop :=
  ∀ t : ℕ, 51 ≤ t → t + 51 ≤ sumProp N → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

theorem pseudoperfect_of_sumProp {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors) (hsum : ∑ d ∈ T, d = sumProp n - n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hlt : n < sumProp n := hab
  have h1 : (∑ d ∈ n.properDivisors \ T, d) + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  change (∑ d ∈ n.properDivisors \ T, d) + (∑ d ∈ T, d) = sumProp n at h1
  omega

theorem not_weird_of_cov {n : ℕ} (h51 : 51 ≤ n) (hcov : Cov n) (hw : n.Weird)
    (hge : 51 ≤ sumProp n - n) : False := by
  have hn : 0 < n := by omega
  have hab : n.Abundant := hw.1
  have hnp : ¬ n.Pseudoperfect := hw.2
  have hlt : n < sumProp n := hab
  have hbound : (sumProp n - n) + 51 ≤ sumProp n := by omega
  obtain ⟨T, hT, hsum⟩ := hcov (sumProp n - n) hge hbound
  exact hnp (pseudoperfect_of_sumProp hn hab T hT hsum)

theorem lift_mid {M p W : ℕ} (R0 : Finset ℕ) (hp : 2 ≤ p) (hcovM : Cov M)
    (hR0_sub : R0 ⊆ (M * p).properDivisors) (hR0_ndvd : ∀ r ∈ R0, ¬ p ∣ r)
    (hres : ∀ rem : ℕ, rem < p → ∃ R ⊆ R0, (∑ d ∈ R, d) % p = rem ∧ ∑ d ∈ R, d ≤ W)
    {t : ℕ} (ht_lo : 51 * p + W ≤ t) (ht_hi : t ≤ p * (sumProp M - 51)) :
    ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t := by
  have hp0 : 0 < p := by omega
  obtain ⟨R, hRsub, hRmod, hRle⟩ := hres (t % p) (Nat.mod_lt t hp0)
  set sR : ℕ := ∑ d ∈ R, d
  have hsRt : sR ≤ t := by omega
  have hdvd : p ∣ t - sR := by
    have hle_div : sR / p ≤ t / p := by
      by_contra hlt
      have h1 : t / p + 1 ≤ sR / p := by omega
      have h2 : p * (t / p) + p ≤ p * (sR / p) := by nlinarith
      have h3 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h4 : sR = p * (sR / p) + sR % p := (Nat.div_add_mod sR p).symm
      have h5 : t % p < p := Nat.mod_lt t hp0
      omega
    refine ⟨t / p - sR / p, ?_⟩
    have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
    have h2 : sR = p * (sR / p) + sR % p := (Nat.div_add_mod sR p).symm
    rw [Nat.mul_sub_left_distrib]
    omega
  set q : ℕ := (t - sR) / p
  have ht_eq : t = p * q + sR := by
    have hmul : p * q = t - sR := Nat.mul_div_cancel' hdvd
    omega
  have h51p : 51 * p ≤ p * q := by omega
  have h51q : 51 ≤ q := by nlinarith
  have hsub51 : 51 ≤ sumProp M - 51 := by nlinarith
  have hq_hi : p * q ≤ p * (sumProp M - 51) := by omega
  have hq_le : q ≤ sumProp M - 51 := by nlinarith
  have hq_bound : q + 51 ≤ sumProp M := by omega
  obtain ⟨T0, hT0sub, hT0sum⟩ := hcovM q h51q hq_bound
  let T1 : Finset ℕ := T0.image (p * ·)
  have hT1sub : T1 ⊆ (M * p).properDivisors := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    have hx' := Nat.mem_properDivisors.1 (hT0sub hx)
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [mul_comm M p]
      exact Nat.mul_dvd_mul_left p hx'.1
    · rw [mul_comm M p]
      exact Nat.mul_lt_mul_of_pos_left hx'.2 hp0
  have hT1sum : ∑ y ∈ T1, y = p * q := by
    change ∑ y ∈ T0.image (p * ·), y = p * q
    rw [Finset.sum_image (by intro a _ b _ h; exact mul_left_cancel₀ hp0.ne' h)]
    rw [← Finset.mul_sum, hT0sum]
  have hdisj : Disjoint T1 R := by
    rw [Finset.disjoint_left]
    intro y hy1 hyR
    rcases Finset.mem_image.1 hy1 with ⟨x, _, rfl⟩
    exact hR0_ndvd (p * x) (hRsub hyR) ⟨x, rfl⟩
  refine ⟨T1 ∪ R, Finset.union_subset hT1sub (Finset.Subset.trans hRsub hR0_sub), ?_⟩
  rw [Finset.sum_union hdisj, hT1sum]
  exact ht_eq.symm

theorem cov_lift {M p W : ℕ} (R0 : Finset ℕ) (hM : 0 < M) (hp : p.Prime)
    (hcovM : Cov M) (hR0_sub : R0 ⊆ (M * p).properDivisors)
    (hR0_ndvd : ∀ r ∈ R0, ¬ p ∣ r)
    (hres : ∀ rem : ℕ, rem < p → ∃ R ⊆ R0, (∑ d ∈ R, d) % p = rem ∧ ∑ d ∈ R, d ≤ W)
    (hlow : ∀ t : ℕ, 51 ≤ t → t ≤ 51 * p + W → ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t)
    (_h102 : 102 ≤ sumProp M)
    (hcond : sumDivs M + 102 * p ≤ p * sumProp M) :
    Cov (M * p) := by
  have hp2 : 2 ≤ p := hp.two_le
  have htop : sumProp (M * p) ≤ 2 * p * (sumProp M - 51) := by
    have hmul := sumProp_mul_prime_le hM hp
    have hsub : p * (sumProp M - 51) + 51 * p = p * sumProp M := by
      rw [Nat.mul_sub_left_distrib]
      have h51p : 51 * p ≤ p * sumProp M := by nlinarith
      omega
    nlinarith
  have hmid : ∀ x : ℕ, 51 ≤ x → x ≤ p * (sumProp M - 51) →
      ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = x := by
    intro x hx51 hxhi
    by_cases hxlo : x ≤ 51 * p + W
    · exact hlow x hx51 hxlo
    · exact lift_mid R0 hp2 hcovM hR0_sub hR0_ndvd hres (by omega) hxhi
  intro t ht51 hthi
  by_cases htle : t ≤ p * (sumProp M - 51)
  · exact hmid t ht51 htle
  · set t' := sumProp (M * p) - t
    have hmul2 : 2 * p * (sumProp M - 51) = p * (sumProp M - 51) + p * (sumProp M - 51) := by ring
    have ht'51 : 51 ≤ t' := by omega
    have ht'hi : t' ≤ p * (sumProp M - 51) := by omega
    obtain ⟨U, hUsub, hUsum⟩ := hmid t' ht'51 ht'hi
    refine ⟨(M * p).properDivisors \ U, Finset.sdiff_subset, ?_⟩
    have hsum := Finset.sum_sdiff (f := fun x => x) hUsub
    change (∑ d ∈ (M * p).properDivisors \ U, d) + ∑ d ∈ U, d = sumProp (M * p) at hsum
    omega

theorem cov_lift_auto {M p W : ℕ} (R0 : Finset ℕ) (hM : 0 < M) (hp : p.Prime)
    (hcovM : Cov M) (hR0_sub : R0 ⊆ (M * p).properDivisors)
    (hR0_ndvd : ∀ r ∈ R0, ¬ p ∣ r)
    (hres : ∀ rem : ℕ, rem < p → ∃ R ⊆ R0, (∑ d ∈ R, d) % p = rem ∧ ∑ d ∈ R, d ≤ W)
    (hlow_bound : 51 * p + W + 51 ≤ sumProp M)
    (hcond : sumDivs M + 102 * p ≤ p * sumProp M) :
    Cov (M * p) := by
  have h102 : 102 ≤ sumProp M := by
    have := hp.two_le
    omega
  have hlow : ∀ t : ℕ, 51 ≤ t → t ≤ 51 * p + W →
      ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t := by
    intro t ht51 hthi
    have hMpos : 0 < M * p := Nat.mul_pos hM hp.pos
    have hsub : M.properDivisors ⊆ (M * p).properDivisors :=
      propDiv_subset_of_dvd hMpos (dvd_mul_right M p)
    obtain ⟨T, hT, hsum⟩ := hcovM t ht51 (by omega)
    exact ⟨T, Finset.Subset.trans hT hsub, hsum⟩
  exact cov_lift R0 hM hp hcovM hR0_sub hR0_ndvd hres hlow h102 hcond

def maskOf : List ℕ → ℕ
  | [] => 1
  | x :: xs =>
    let m := maskOf xs
    m ||| (m <<< x)

def allBits (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len == 0 then true else m.testBit lo
  | _ + 1, _, 0 => true
  | _ + 1, lo, 1 => m.testBit lo
  | d + 1, lo, len =>
    let half := len / 2
    allBits m d lo half && allBits m d (lo + half) (len - half)

theorem allBits_sound {m lo len t : ℕ} : ∀ d,
    allBits m d lo len = true → lo ≤ t → t < lo + len → len ≤ 2 ^ d → m.testBit t = true
  | 0, h, hlo, hhi, h2 => by
    have hlen1 : len ≤ 1 := by simpa using h2
    have hne : len ≠ 0 := by omega
    have hbeq : (len == 0) = false := beq_false_of_ne hne
    have hteq : t = lo := by omega
    subst hteq
    simpa [allBits, hbeq] using h
  | d + 1, h, hlo, hhi, h2 => by
    cases len with
    | zero => omega
    | succ len' =>
      cases len' with
      | zero =>
        have hteq : t = lo := by omega
        subst hteq
        simpa [allBits] using h
      | succ len'' =>
        simp only [allBits, Bool.and_eq_true] at h
        set half : ℕ := (len'' + 2) / 2
        have hhalf1 : half ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have hhalf2 : len'' + 2 - half ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        by_cases hlt : t < lo + half
        · exact allBits_sound d h.1 hlo hlt hhalf1
        · exact allBits_sound d h.2 (by omega) (by omega) hhalf2

theorem testBit_one_eq_zero {t : ℕ} (ht : (1 : ℕ).testBit t = true) : t = 0 := by
  cases t with
  | zero => rfl
  | succ k =>
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at ht
    have h2 : 1 < 2 ^ (k + 1) :=
      lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (Nat.succ_pos k))
    rw [Nat.div_eq_of_lt h2] at ht
    simp at ht

theorem maskOf_sound : ∀ (L : List ℕ) (t : ℕ),
    (maskOf L).testBit t = true → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t
  | [], t, ht => by
    have : t = 0 := testBit_one_eq_zero ht
    subst this
    exact ⟨[], List.Sublist.slnil, rfl⟩
  | x :: xs, t, ht => by
    simp only [maskOf, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · obtain ⟨S, hsub, hsum⟩ := maskOf_sound xs t ht
      exact ⟨S, List.Sublist.cons x hsub, hsum⟩
    · rw [Nat.testBit_shiftLeft] at ht
      simp only [decide_eq_true_eq, Bool.and_eq_true] at ht
      obtain ⟨hxle, ht'⟩ := ht
      obtain ⟨S, hsub, hsum⟩ := maskOf_sound xs (t - x) ht'
      exact ⟨x :: S, List.Sublist.cons_cons x hsub, by simp only [List.sum_cons]; omega⟩

theorem list_sum_toFinset : ∀ (S : List ℕ), S.Nodup → ∑ d ∈ S.toFinset, d = S.sum
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), list_sum_toFinset xs hnd.2, List.sum_cons]

theorem subset_of_sublist {N : ℕ} {L S : List ℕ} (hnd : L.Nodup)
    (hL : ∀ d ∈ L, d ∈ N.properDivisors) (hsub : S.Sublist L) :
    ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = S.sum := by
  have hSnd : S.Nodup := hsub.nodup hnd
  refine ⟨S.toFinset, ?_, ?_⟩
  · intro d hd
    rw [List.mem_toFinset] at hd
    exact hL d (hsub.mem hd)
  · exact list_sum_toFinset S hSnd

theorem mem_properDivisors_iff_mod {d n : ℕ} :
    d ∈ n.properDivisors ↔ d < n ∧ n % d = 0 := by
  rw [Nat.mem_properDivisors, Nat.dvd_iff_mod_eq_zero, and_comm]


def baseL22425 : List ℕ := [7475, 4485, 1725, 1495, 975, 897, 575, 345, 325, 299, 195, 115, 75, 69, 65, 39, 25, 23, 15, 13, 5, 3, 1]
def smallL : List ℕ := [39, 37, 25, 23, 15, 13, 5, 3, 1]

theorem baseL22425_nodup : baseL22425.Nodup := by decide
theorem smallL_nodup : smallL.Nodup := by decide
theorem baseL22425_prop_bool : baseL22425.all (fun d => d < 22425 && 22425 % d == 0) = true := by decide
theorem smallL_prop_bool : smallL.all (fun d => d < 829725 && 829725 % d == 0) = true := by decide

theorem baseL22425_prop : ∀ d ∈ baseL22425, d ∈ (22425 : ℕ).properDivisors := by
  intro d hd
  have hb := List.all_eq_true.1 baseL22425_prop_bool d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact mem_properDivisors_iff_mod.2 hb

theorem smallL_prop : ∀ d ∈ smallL, d ∈ (829725 : ℕ).properDivisors := by
  intro d hd
  have hb := List.all_eq_true.1 smallL_prop_bool d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact mem_properDivisors_iff_mod.2 hb

theorem sumDivs_22425 : sumDivs 22425 = 41664 := by
  have hsd75 : sumDivs 75 = 124 := by
    have h3 : (75 : ℕ) = 3 * 5 ^ 2 := by decide
    rw [h3, sumDivs_mul_prime_pow (by decide : Nat.Prime 5) (by decide)]
    have hs3 : sumDivs 3 = 4 := by decide
    rw [hs3]; decide
  have hc1 : Nat.Coprime 75 (13 ^ 1) := by decide
  have h975 : (975 : ℕ) = 75 * 13 ^ 1 := by decide
  have hsd975 : sumDivs 975 = 1736 := by
    rw [h975, sumDivs_mul_coprime hc1, hsd75, sumDivs_prime_pow (by decide : Nat.Prime 13) 1]
    decide
  have hc2 : Nat.Coprime 975 (23 ^ 1) := by decide
  have h22425 : (22425 : ℕ) = 975 * 23 ^ 1 := by decide
  rw [h22425, sumDivs_mul_coprime hc2, hsd975, sumDivs_prime_pow (by decide : Nat.Prime 23) 1]
  decide

theorem sumProp_22425 : sumProp 22425 = 19239 := by
  have := sumDivs_eq_sumProp_add 22425
  rw [sumDivs_22425] at this
  omega

theorem baseL22425_cov_bool : allBits (maskOf baseL22425) 15 51 19138 = true := by decide
theorem smallL_cov_bool :
    ([1, 3, 4, 5, 6, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50] : List ℕ).all
      (fun t => (maskOf smallL).testBit t) = true := by decide

theorem cov_22425 : Cov 22425 := by
  intro t ht51 hthi
  rw [sumProp_22425] at hthi
  have hbit : (maskOf baseL22425).testBit t = true :=
    allBits_sound 15 baseL22425_cov_bool ht51 (by omega) (by decide)
  obtain ⟨S, hsub, hsum⟩ := maskOf_sound baseL22425 t hbit
  obtain ⟨T, hTsub, hTsum⟩ := subset_of_sublist baseL22425_nodup baseL22425_prop hsub
  exact ⟨T, hTsub, hTsum.trans hsum⟩

theorem small_cov_829725 {D : ℕ} (h0 : 0 < D) (h51 : D < 51)
    (hne2 : D ≠ 2) (hne7 : D ≠ 7) (hne10 : D ≠ 10)
    (hne11 : D ≠ 11) (hne12 : D ≠ 12) (hne35 : D ≠ 35) :
    ∃ T ⊆ (829725 : ℕ).properDivisors, ∑ d ∈ T, d = D := by
  have hmem : D ∈ ([1, 3, 4, 5, 6, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hall := List.all_eq_true.1 smallL_cov_bool D hmem
  obtain ⟨S, hsub, hsum⟩ := maskOf_sound smallL D hall
  obtain ⟨T, hTsub, hTsum⟩ := subset_of_sublist smallL_nodup smallL_prop hsub
  exact ⟨T, hTsub, hTsum.trans hsum⟩

theorem cov_qlift {M q : ℕ} (hq : q.Prime) (hq37 : 37 ≤ q) (hqM : ¬ q ∣ M)
    (h3M : 3 ∣ M) (hMpos : 0 < M) (hcovM : Cov M) (hbig : 54 * q + 51 ≤ sumProp M) :
    ∀ e : ℕ, Cov (M * q ^ e) := by
  have hR0_ndvd : ∀ r ∈ M.properDivisors, ¬ q ∣ r := by
    intro r hr hqr
    exact hqM (dvd_trans hqr (Nat.mem_properDivisors.1 hr).1)
  have hres : ∀ rem : ℕ, rem < q →
      ∃ R ⊆ M.properDivisors, (∑ d ∈ R, d) % q = rem ∧ ∑ d ∈ R, d ≤ 3 * q := by
    intro rem hrem
    by_cases h0 : rem = 0
    · subst h0; exact ⟨∅, Finset.empty_subset _, by rw [Finset.sum_empty]; simp, by rw [Finset.sum_empty]; omega⟩
    · obtain ⟨R, hRsub, hRsum⟩ := hcovM (rem + 2 * q) (by omega) (by omega)
      refine ⟨R, hRsub, ?_, ?_⟩
      · rw [hRsum, show rem + 2 * q = rem + q * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
      · rw [hRsum]; omega
  intro e
  induction e with
  | zero => simpa using hcovM
  | succ k ih =>
    have hMkpos : 0 < M * q ^ k := Nat.mul_pos hMpos (pow_pos hq.pos k)
    have hMkdvd : M ∣ M * q ^ k * q := dvd_mul_of_dvd_left (dvd_mul_right M (q ^ k)) q
    have hR0_sub : M.properDivisors ⊆ (M * q ^ k * q).properDivisors :=
      propDiv_subset_of_dvd (Nat.mul_pos hMkpos hq.pos) hMkdvd
    have hsp : 54 * q + 51 ≤ sumProp (M * q ^ k) :=
      le_trans hbig (sumProp_le_of_dvd hMkpos (dvd_mul_right M (q ^ k)))
    have hlow : 51 * q + 3 * q + 51 ≤ sumProp (M * q ^ k) := by omega
    have h3Mk : 3 ∣ M * q ^ k := dvd_mul_of_dvd_left h3M _
    have h3lt : 3 < M * q ^ k := by
      have hM3 : 3 < M := by
        by_contra hle
        have hsumM : sumProp M ≤ 4 := by
          have : M ≤ 3 := by omega
          have hlt3 : M = 1 ∨ M = 2 ∨ M = 3 := by omega
          rcases hlt3 with rfl | rfl | rfl <;> decide
        omega
      have hp1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq.pos
      nlinarith
    have h4 := sumDivs_le_four_sumProp h3Mk h3lt
    have hcond : sumDivs (M * q ^ k) + 102 * q ≤ q * sumProp (M * q ^ k) := by nlinarith
    have hstep := cov_lift_auto M.properDivisors hMkpos hq ih hR0_sub hR0_ndvd hres hlow hcond
    simpa [pow_succ, mul_assoc] using hstep

def R5 : Finset ℕ := {1, 3, 13}
theorem R5_res : ∀ rem : ℕ, rem < 5 → ∃ R ⊆ R5, (∑ d ∈ R, d) % 5 = rem ∧ ∑ d ∈ R, d ≤ 17 := by
  intro rem hrem
  have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨∅, Finset.empty_subset _, by decide, by decide⟩
  · refine ⟨{1}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 13}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3}, ?_, by decide, by decide⟩; decide
theorem R5_ndvd : ∀ r ∈ R5, ¬ 5 ∣ r := by decide

def R13 : Finset ℕ := {1, 3, 5, 15, 23}
theorem R13_res : ∀ rem : ℕ, rem < 13 → ∃ R ⊆ R13, (∑ d ∈ R, d) % 13 = rem ∧ ∑ d ∈ R, d ≤ 38 := by
  intro rem hrem
  have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨
      rem = 7 ∨ rem = 8 ∨ rem = 9 ∨ rem = 10 ∨ rem = 11 ∨ rem = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨∅, Finset.empty_subset _, by decide, by decide⟩
  · refine ⟨{1}, ?_, by decide, by decide⟩; decide
  · refine ⟨{15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{23}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 23}, ?_, by decide, by decide⟩; decide
  · refine ⟨{15, 23}, ?_, by decide, by decide⟩; decide
theorem R13_ndvd : ∀ r ∈ R13, ¬ 13 ∣ r := by decide

def R23 : Finset ℕ := {1, 3, 5, 13, 15, 25}
theorem R23_res : ∀ rem : ℕ, rem < 23 → ∃ R ⊆ R23, (∑ d ∈ R, d) % 23 = rem ∧ ∑ d ∈ R, d ≤ 58 := by
  intro rem hrem
  have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨
      rem = 7 ∨ rem = 8 ∨ rem = 9 ∨ rem = 10 ∨ rem = 11 ∨ rem = 12 ∨ rem = 13 ∨
      rem = 14 ∨ rem = 15 ∨ rem = 16 ∨ rem = 17 ∨ rem = 18 ∨ rem = 19 ∨ rem = 20 ∨
      rem = 21 ∨ rem = 22 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨∅, Finset.empty_subset _, by decide, by decide⟩
  · refine ⟨{1}, ?_, by decide, by decide⟩; decide
  · refine ⟨{25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 5, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 5, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5, 13, 15, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{13}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 13}, ?_, by decide, by decide⟩; decide
  · refine ⟨{15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 13}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 5, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 5, 13}, ?_, by decide, by decide⟩; decide
theorem R23_ndvd : ∀ r ∈ R23, ¬ 23 ∣ r := by decide

theorem cov_22425_pow5 (k : ℕ) : Cov (22425 * 5 ^ k) := by
  induction k with
  | zero => simpa using cov_22425
  | succ k ih =>
    have hM : 0 < 22425 * 5 ^ k := Nat.mul_pos (by decide) (pow_pos (by decide) k)
    have h3M : 3 ∣ 22425 * 5 ^ k := dvd_mul_of_dvd_left (by decide) _
    have h3lt : 3 < 22425 * 5 ^ k := by have hp1 : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide); omega
    have h22425_dvd : 22425 ∣ 22425 * 5 ^ k * 5 := dvd_mul_of_dvd_left (dvd_mul_right 22425 (5 ^ k)) 5
    have hR0_sub : R5 ⊆ (22425 * 5 ^ k * 5).properDivisors := by
      intro r hr
      have hr22425 : r ∈ (22425 : ℕ).properDivisors := by revert r hr; decide
      exact propDiv_subset_of_dvd (Nat.mul_pos hM (by decide)) h22425_dvd hr22425
    have hsp : 19239 ≤ sumProp (22425 * 5 ^ k) :=
      calc 19239 = sumProp 22425 := sumProp_22425.symm
        _ ≤ sumProp (22425 * 5 ^ k) := sumProp_le_of_dvd hM (dvd_mul_right 22425 (5 ^ k))
    have hcond : sumDivs (22425 * 5 ^ k) + 102 * 5 ≤ 5 * sumProp (22425 * 5 ^ k) := by
      have h4 := sumDivs_le_four_sumProp h3M h3lt
      omega
    have hstep := cov_lift_auto R5 hM (by decide : Nat.Prime 5) ih hR0_sub R5_ndvd R5_res (by omega) hcond
    simpa [pow_succ, mul_assoc] using hstep

theorem cov_slot_22425 {e5 e13 e23 : ℕ} (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he23 : 1 ≤ e23) :
    Cov (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23) := by
  have hbase : Cov (3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1) := by
    have heq : 3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 = 22425 * 5 ^ (e5 - 2) := by
      have hp5 : 5 ^ e5 = 5 ^ 2 * 5 ^ (e5 - 2) := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
      rw [hp5]; ring
    rw [heq]; exact cov_22425_pow5 (e5 - 2)
  have hstep13 : ∀ k : ℕ, Cov (3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have hM : 0 < 3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k := by positivity
      have h3M : 3 ∣ 3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _) _
      have h22425 : 22425 ∣ 3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k := by
        have hp5 : 5 ^ e5 = 5 ^ 2 * 5 ^ (e5 - 2) := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
        rw [hp5]; exact ⟨5 ^ (e5 - 2) * 13 ^ k, by ring⟩
      have h3lt : 3 < 3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k := by
        have h1 := Nat.le_of_dvd hM h22425; omega
      have hR0_sub : R13 ⊆ (3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k * 13).properDivisors := by
        intro r hr
        have hr22425 : r ∈ (22425 : ℕ).properDivisors := by revert r hr; decide
        exact propDiv_subset_of_dvd (Nat.mul_pos hM (by decide)) (dvd_mul_of_dvd_left h22425 13) hr22425
      have hsp : 19239 ≤ sumProp (3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k) :=
        calc 19239 = sumProp 22425 := sumProp_22425.symm
          _ ≤ sumProp (3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k) := sumProp_le_of_dvd hM h22425
      have hcond : sumDivs (3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k) + 102 * 13 ≤
          13 * sumProp (3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ k) := by
        have h4 := sumDivs_le_four_sumProp h3M h3lt; omega
      have hs := cov_lift_auto R13 hM (by decide : Nat.Prime 13) ih hR0_sub R13_ndvd R13_res (by omega) hcond
      simpa [pow_succ, mul_assoc] using hs
  have hmid : Cov (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1) := by
    have hp13 : 13 ^ e13 = 13 ^ 1 * 13 ^ (e13 - 1) := by rw [← pow_add, show 1 + (e13 - 1) = e13 by omega]
    have heq : 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 = 3 * 5 ^ e5 * 13 ^ 1 * 23 ^ 1 * 13 ^ (e13 - 1) := by rw [hp13]; ring
    rw [heq]; exact hstep13 (e13 - 1)
  have hstep23 : ∀ k : ℕ, Cov (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k) := by
    intro k
    induction k with
    | zero => simpa using hmid
    | succ k ih =>
      have hM : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k := by positivity
      have h3M : 3 ∣ 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _) _
      have h22425 : 22425 ∣ 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k := by
        have hp5 : 5 ^ e5 = 5 ^ 2 * 5 ^ (e5 - 2) := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
        have hp13 : 13 ^ e13 = 13 ^ 1 * 13 ^ (e13 - 1) := by rw [← pow_add, show 1 + (e13 - 1) = e13 by omega]
        rw [hp5, hp13]; exact ⟨5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ k, by ring⟩
      have h3lt : 3 < 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k := by
        have h1 := Nat.le_of_dvd hM h22425; omega
      have hR0_sub : R23 ⊆ (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k * 23).properDivisors := by
        intro r hr
        have hr22425 : r ∈ (22425 : ℕ).properDivisors := by revert r hr; decide
        exact propDiv_subset_of_dvd (Nat.mul_pos hM (by decide)) (dvd_mul_of_dvd_left h22425 23) hr22425
      have hsp : 19239 ≤ sumProp (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k) :=
        calc 19239 = sumProp 22425 := sumProp_22425.symm
          _ ≤ sumProp (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k) := sumProp_le_of_dvd hM h22425
      have hcond : sumDivs (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k) + 102 * 23 ≤
          23 * sumProp (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ k) := by
        have h4 := sumDivs_le_four_sumProp h3M h3lt; omega
      have hs := cov_lift_auto R23 hM (by decide : Nat.Prime 23) ih hR0_sub R23_ndvd R23_res (by omega) hcond
      simpa [pow_succ, mul_assoc] using hs
  have hp23 : 23 ^ e23 = 23 ^ 1 * 23 ^ (e23 - 1) := by rw [← pow_add, show 1 + (e23 - 1) = e23 by omega]
  have heq : 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ 1 * 23 ^ (e23 - 1) := by rw [hp23]; ring
  rw [heq]; exact hstep23 (e23 - 1)

theorem cov_slot_prefix {e5 e13 e23 e37 : ℕ}
    (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he23 : 1 ≤ e23) (_he37 : 1 ≤ e37) :
    Cov (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37) := by
  set B1 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23
  have hB1 : Cov B1 := cov_slot_22425 he5 he13 he23
  have hB1_pos : 0 < B1 := by positivity
  have h3_B1 : 3 ∣ B1 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _
  have h22425_B1 : 22425 ∣ B1 := by
    have hp5 : 5 ^ e5 = 5 ^ 2 * 5 ^ (e5 - 2) := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
    have hp13 : 13 ^ e13 = 13 ^ 1 * 13 ^ (e13 - 1) := by rw [← pow_add, show 1 + (e13 - 1) = e13 by omega]
    have hp23 : 23 ^ e23 = 23 ^ 1 * 23 ^ (e23 - 1) := by rw [← pow_add, show 1 + (e23 - 1) = e23 by omega]
    dsimp [B1]; rw [hp5, hp13, hp23]
    exact ⟨5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1), by ring⟩
  have hsp_B1 : 19239 ≤ sumProp B1 :=
    calc 19239 = sumProp 22425 := sumProp_22425.symm
      _ ≤ sumProp B1 := sumProp_le_of_dvd hB1_pos h22425_B1
  have h37_nd : ¬ 37 ∣ B1 := by
    intro hd
    have hp37 : Nat.Prime 37 := by decide
    rcases hp37.dvd_mul.1 hd with h3513 | h23
    · rcases hp37.dvd_mul.1 h3513 with h35 | h13
      · rcases hp37.dvd_mul.1 h35 with h3 | h5
        · exact absurd (Nat.le_of_dvd (by decide) h3) (by decide)
        · exact absurd (Nat.le_of_dvd (by decide) (hp37.dvd_of_dvd_pow h5)) (by decide)
      · exact absurd (Nat.le_of_dvd (by decide) (hp37.dvd_of_dvd_pow h13)) (by decide)
    · exact absurd (Nat.le_of_dvd (by decide) (hp37.dvd_of_dvd_pow h23)) (by decide)
  exact cov_qlift (by decide : Nat.Prime 37) (by decide) h37_nd h3_B1 hB1_pos hB1 (by omega) e37
def fastGcd : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => Nat.gcd a b
  | f + 1, a, b => if b == 0 then a else fastGcd f b (a % b)

theorem fastGcd_eq : ∀ f a b : ℕ, fastGcd f a b = Nat.gcd a b
  | 0, _, _ => rfl
  | f + 1, a, b => by
    simp only [fastGcd]
    by_cases hb : b = 0
    · subst hb; simp
    · simp only [beq_iff_eq, hb, ↓reduceIte]
      rw [fastGcd_eq f b (a % b), Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]

def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 2]

def wheelB (q : ℕ) : Bool :=
  smallPrimes.all (fun p => q % p != 0)

theorem smallPrimes_lt55 : smallPrimes.all (fun p => 2 ≤ p && p < 55) = true := by decide

theorem wheelB_of_prime_ge55 {q : ℕ} (hq : q.Prime) (hle : 55 ≤ q) : wheelB q = true := by
  rw [wheelB, List.all_eq_true]
  intro p hp
  have hb := List.all_eq_true.1 smallPrimes_lt55 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd p hdvd with hp1 | hpq
  · omega
  · omega

def okB (u s : ℕ) : Bool :=
  (s < 2 * u) && (let g := fastGcd 120 s u; g == 1 || g == 3 || g == 5)

def remNum (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => q * remNum (q + 2) k

def remDen (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (q - 1) * remDen (q + 2) k

def okRem (u s q rem : ℕ) : Bool :=
  2 * u * remDen q rem < s * remNum q rem

theorem remDen_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < remDen q k
  | 0, _, _ => by simp [remDen]
  | k + 1, q, hq => by
    simp only [remDen]
    exact Nat.mul_pos (by omega) (remDen_pos k (q + 2) (by omega))

theorem remRatio_mono : ∀ (k q q' : ℕ), 2 ≤ q → q ≤ q' →
    remNum q' k * remDen q k ≤ remNum q k * remDen q' k
  | 0, _, _, _, _ => by simp [remNum, remDen]
  | k + 1, q, q', hq, hle => by
    simp only [remNum, remDen]
    have hsingle : q' * (q - 1) ≤ q * (q' - 1) := by
      cases q with
      | zero => omega
      | succ a =>
        cases q' with
        | zero => omega
        | succ b =>
          simp only [Nat.add_sub_cancel]
          nlinarith
    have ih := remRatio_mono k (q + 2) (q' + 2) (by omega) (by omega)
    calc (q' * remNum (q' + 2) k) * ((q - 1) * remDen (q + 2) k)
        = (q' * (q - 1)) * (remNum (q' + 2) k * remDen (q + 2) k) := by ring
      _ ≤ (q * (q' - 1)) * (remNum (q + 2) k * remDen (q' + 2) k) :=
        Nat.mul_le_mul hsingle ih
      _ = (q * remNum (q + 2) k) * ((q' - 1) * remDen (q' + 2) k) := by ring

theorem remNum_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < remNum q k
  | 0, _, _ => by simp [remNum]
  | k + 1, q, hq => by
    simp only [remNum]
    exact Nat.mul_pos (by omega) (remNum_pos k (q + 2) (by omega))

theorem okRem_mono {u s q q' k : ℕ} (hq : 2 ≤ q) (hle : q ≤ q')
    (hok : okRem u s q' k = true) : okRem u s q k = true := by
  simp only [okRem, decide_eq_true_eq] at hok ⊢
  have hnum' : 0 < remNum q' k := remNum_pos k q' (by omega)
  have hratio := remRatio_mono k q q' hq hle
  have hmul : (2 * u * remDen q k) * remNum q' k < (s * remNum q k) * remNum q' k := by
    calc (2 * u * remDen q k) * remNum q' k
        = 2 * u * (remNum q' k * remDen q k) := by ring
      _ ≤ 2 * u * (remNum q k * remDen q' k) := Nat.mul_le_mul_left _ hratio
      _ = (2 * u * remDen q' k) * remNum q k := by ring
      _ < (s * remNum q' k) * remNum q k :=
        Nat.mul_lt_mul_of_pos_right hok (remNum_pos k q hq)
      _ = (s * remNum q k) * remNum q' k := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

def ysPred : List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | x :: xs, cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ ysPred xs (x.1 + 2)

theorem ys_foldr_eq (ys : List (ℕ × ℕ)) (cutoff : ℕ) :
    (ys.foldr (fun x rest c => c ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) cutoff) = ysPred ys cutoff := by
  induction ys generalizing cutoff with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, ysPred]
    rw [ih (x.1 + 2)]

def prodP (ys : List (ℕ × ℕ)) : ℕ := (ys.map fun (p, e) => p ^ e).prod
def prodS (ys : List (ℕ × ℕ)) : ℕ := (ys.map fun (p, e) => sigmaPE p e).prod

theorem prodP_pos (ys : List (ℕ × ℕ)) (c : ℕ) (hy : ysPred ys c) : 0 < prodP ys := by
  induction ys generalizing c with
  | nil => simp [prodP]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    rcases hy with ⟨_, h2, _, _, _, htl⟩
    simp only [prodP, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (by omega) e) (ih (q + 2) htl)

theorem single_sigma_lt {c q e : ℕ} (hc : 2 ≤ c) (hcq : c ≤ q) (_he : 1 ≤ e) :
    sigmaPE q e * (c - 1) < q ^ e * c := by
  have h1 : (q - 1) * sigmaPE q e < q * q ^ e := by
    have hmul := mul_sub_sigmaPE q e (by omega)
    rw [pow_succ'] at hmul
    omega
  have hq1 : 0 < q - 1 := by omega
  have hle : q * (c - 1) ≤ c * (q - 1) := by
    cases c with
    | zero => omega
    | succ a =>
      cases q with
      | zero => omega
      | succ b =>
        simp only [Nat.add_sub_cancel]
        nlinarith
  have hmul2 : (sigmaPE q e * (c - 1)) * (q - 1) < (q ^ e * c) * (q - 1) := by
    calc (sigmaPE q e * (c - 1)) * (q - 1)
        = ((q - 1) * sigmaPE q e) * (c - 1) := by ring
      _ < (q * q ^ e) * (c - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = q ^ e * (q * (c - 1)) := by ring
      _ ≤ q ^ e * (c * (q - 1)) := Nat.mul_le_mul_left _ hle
      _ = (q ^ e * c) * (q - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul2

theorem ys_sigma_rem_le : ∀ (ys : List (ℕ × ℕ)) (c : ℕ), 2 ≤ c → ysPred ys c →
    prodS ys * remDen c ys.length ≤ prodP ys * remNum c ys.length
  | [], _, _, _ => by simp [prodS, prodP, remDen, remNum]
  | (q, e) :: xs, c, hc, hy => by
    rcases hy with ⟨hcq, _, _, _, he, htl⟩
    have ih := ys_sigma_rem_le xs (q + 2) (by omega) htl
    have hden' : 0 < remDen (q + 2) xs.length := remDen_pos xs.length (q + 2) (by omega)
    have hratio := remRatio_mono xs.length (c + 2) (q + 2) (by omega) (by omega)
    have htl_c : prodS xs * remDen (c + 2) xs.length ≤ prodP xs * remNum (c + 2) xs.length := by
      have hmul : (prodS xs * remDen (c + 2) xs.length) * remDen (q + 2) xs.length ≤
          (prodP xs * remNum (c + 2) xs.length) * remDen (q + 2) xs.length := by
        calc (prodS xs * remDen (c + 2) xs.length) * remDen (q + 2) xs.length
            = (prodS xs * remDen (q + 2) xs.length) * remDen (c + 2) xs.length := by ring
          _ ≤ (prodP xs * remNum (q + 2) xs.length) * remDen (c + 2) xs.length :=
            Nat.mul_le_mul_right _ ih
          _ = prodP xs * (remNum (q + 2) xs.length * remDen (c + 2) xs.length) := by ring
          _ ≤ prodP xs * (remNum (c + 2) xs.length * remDen (q + 2) xs.length) :=
            Nat.mul_le_mul_left _ hratio
          _ = (prodP xs * remNum (c + 2) xs.length) * remDen (q + 2) xs.length := by ring
      exact Nat.le_of_mul_le_mul_right hmul hden'
    have hsingle := le_of_lt (single_sigma_lt hc hcq he)
    simp only [prodS, prodP, List.map_cons, List.prod_cons, List.length_cons, remDen, remNum]
    calc (sigmaPE q e * prodS xs) * ((c - 1) * remDen (c + 2) xs.length)
        = (sigmaPE q e * (c - 1)) * (prodS xs * remDen (c + 2) xs.length) := by ring
      _ ≤ (q ^ e * c) * (prodP xs * remNum (c + 2) xs.length) :=
        Nat.mul_le_mul hsingle htl_c
      _ = (q ^ e * prodP xs) * (c * remNum (c + 2) xs.length) := by ring

theorem ys_sigma_rem_lt {q e c : ℕ} {xs : List (ℕ × ℕ)} (hc : 2 ≤ c)
    (hy : ysPred ((q, e) :: xs) c) :
    prodS ((q, e) :: xs) * remDen c ((q, e) :: xs).length <
      prodP ((q, e) :: xs) * remNum c ((q, e) :: xs).length := by
  rcases hy with ⟨hcq, _, _, _, he, htl⟩
  have hsingle := single_sigma_lt hc hcq he
  have htl_q := ys_sigma_rem_le xs (q + 2) (by omega) htl
  have hden' : 0 < remDen (q + 2) xs.length := remDen_pos xs.length (q + 2) (by omega)
  have hratio := remRatio_mono xs.length (c + 2) (q + 2) (by omega) (by omega)
  have htl_c : prodS xs * remDen (c + 2) xs.length ≤ prodP xs * remNum (c + 2) xs.length := by
    have hmul : (prodS xs * remDen (c + 2) xs.length) * remDen (q + 2) xs.length ≤
        (prodP xs * remNum (c + 2) xs.length) * remDen (q + 2) xs.length := by
      calc (prodS xs * remDen (c + 2) xs.length) * remDen (q + 2) xs.length
          = (prodS xs * remDen (q + 2) xs.length) * remDen (c + 2) xs.length := by ring
        _ ≤ (prodP xs * remNum (q + 2) xs.length) * remDen (c + 2) xs.length :=
          Nat.mul_le_mul_right _ htl_q
        _ = prodP xs * (remNum (q + 2) xs.length * remDen (c + 2) xs.length) := by ring
        _ ≤ prodP xs * (remNum (c + 2) xs.length * remDen (q + 2) xs.length) :=
          Nat.mul_le_mul_left _ hratio
        _ = (prodP xs * remNum (c + 2) xs.length) * remDen (q + 2) xs.length := by ring
    exact Nat.le_of_mul_le_mul_right hmul hden'
  have hpos_tl : 0 < prodP xs * remNum (c + 2) xs.length :=
    Nat.mul_pos (prodP_pos xs (q + 2) htl) (remNum_pos xs.length (c + 2) (by omega))
  simp only [prodS, prodP, List.map_cons, List.prod_cons, List.length_cons, remDen, remNum]
  calc (sigmaPE q e * prodS xs) * ((c - 1) * remDen (c + 2) xs.length)
      = (sigmaPE q e * (c - 1)) * (prodS xs * remDen (c + 2) xs.length) := by ring
    _ ≤ (sigmaPE q e * (c - 1)) * (prodP xs * remNum (c + 2) xs.length) :=
      Nat.mul_le_mul_left _ htl_c
    _ < (q ^ e * c) * (prodP xs * remNum (c + 2) xs.length) :=
      Nat.mul_lt_mul_of_pos_right hsingle hpos_tl
    _ = (q ^ e * prodP xs) * (c * remNum (c + 2) xs.length) := by ring

theorem okRem_of_abundant {u s q e c : ℕ} {xs : List (ℕ × ℕ)} (_hc : 2 ≤ c)
    (hy : ysPred ((q, e) :: xs) c)
    (hab : 2 * (u * prodP ((q, e) :: xs)) < s * prodS ((q, e) :: xs)) :
    okRem u s q (((q, e) :: xs).length) = true := by
  have hq : 2 ≤ q := by rcases hy with ⟨hcq, _⟩; omega
  have hyq : ysPred ((q, e) :: xs) q := ⟨le_rfl, hy.2⟩
  simp only [okRem, decide_eq_true_eq]
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, zero_mul] at hab
    omega
  have hden_pos : 0 < remDen q ((q, e) :: xs).length := remDen_pos _ q hq
  have hp_pos : 0 < prodP ((q, e) :: xs) := prodP_pos _ q hyq
  have hlt := ys_sigma_rem_lt hq hyq
  have hmul : (2 * u * remDen q ((q, e) :: xs).length) * prodP ((q, e) :: xs) <
      (s * remNum q ((q, e) :: xs).length) * prodP ((q, e) :: xs) := by
    calc (2 * u * remDen q ((q, e) :: xs).length) * prodP ((q, e) :: xs)
        = (2 * (u * prodP ((q, e) :: xs))) * remDen q ((q, e) :: xs).length := by ring
      _ < (s * prodS ((q, e) :: xs)) * remDen q ((q, e) :: xs).length :=
        Nat.mul_lt_mul_of_pos_right hab hden_pos
      _ = s * (prodS ((q, e) :: xs) * remDen q ((q, e) :: xs).length) := by ring
      _ < s * (prodP ((q, e) :: xs) * remNum q ((q, e) :: xs).length) :=
        Nat.mul_lt_mul_of_pos_left hlt hs_pos
      _ = (s * remNum q ((q, e) :: xs).length) * prodP ((q, e) :: xs) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem last_q_bounds {u s q e : ℕ} (hs51 : 51 ≤ s) (hdef : s < 2 * u) (hq : 2 ≤ q) (he : 1 ≤ e)
    (hab : 2 * u * q ^ e < s * sigmaPE q e)
    (hle50 : s * sigmaPE q e - 2 * u * q ^ e ≤ 50) :
    s ≤ (2 * u - s) * q + 50 ∧ (2 * u - s) * q < 2 * u := by
  set delta : ℕ := 2 * u - s
  have h2u : 2 * u = s + delta := by omega
  have hup : delta * q < 2 * u := by
    have hmul : 2 * u * q ^ e * (q - 1) < s * ((q - 1) * sigmaPE q e) := by
      calc 2 * u * q ^ e * (q - 1)
          < s * sigmaPE q e * (q - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = s * ((q - 1) * sigmaPE q e) := by ring
    have hsig := mul_sub_sigmaPE q e (by omega)
    have hmul2 : s * ((q - 1) * sigmaPE q e) < s * q ^ (e + 1) := by
      have : (q - 1) * sigmaPE q e < q ^ (e + 1) := by omega
      have hs0 : 0 < s := by omega
      exact Nat.mul_lt_mul_of_pos_left this hs0
    have hlt3 : (2 * u * (q - 1)) * q ^ e < (s * q) * q ^ e := by
      calc (2 * u * (q - 1)) * q ^ e
          = 2 * u * q ^ e * (q - 1) := by ring
        _ < s * q ^ (e + 1) := lt_trans hmul hmul2
        _ = (s * q) * q ^ e := by rw [pow_succ]; ring
    have hlt4 : 2 * u * (q - 1) < s * q := Nat.lt_of_mul_lt_mul_right hlt3
    cases q with
    | zero => omega
    | succ q' =>
      simp only [Nat.add_sub_cancel] at hlt4
      rw [h2u] at hlt4 ⊢
      nlinarith
  have hlo : s ≤ delta * q + 50 := by
    cases e with
    | zero => omega
    | succ e' =>
      cases e' with
      | zero =>
        have hsig1 : sigmaPE q 1 = q + 1 := by simp [sigmaPE, Finset.sum_range_succ]; ring
        rw [hsig1, pow_one, h2u] at hle50 hab
        have h1 : (s + delta) * q = s * q + delta * q := by ring
        have h2 : s * (q + 1) = s * q + s := by ring
        rw [h1, h2] at hle50 hab
        omega
      | succ e'' =>
        by_contra hnot
        have hdle : delta * q ≤ s := by omega
        have hsig2 : q ^ (e'' + 2) + q ^ (e'' + 1) + 1 ≤ sigmaPE q (e'' + 2) := by
          rw [sigmaPE_succ q (e'' + 1), sigmaPE_succ q e'']
          have hpow2 : q ^ (e'' + 1 + 1) = q ^ (e'' + 2) := rfl
          rw [hpow2]
          have hpos := sigmaPE_pos q e''
          omega
        have hpow_mul : delta * q ^ (e'' + 2) ≤ s * q ^ (e'' + 1) := by
          calc delta * q ^ (e'' + 2)
              = (delta * q) * q ^ (e'' + 1) := by rw [pow_succ]; ring
            _ ≤ s * q ^ (e'' + 1) := Nat.mul_le_mul_right _ hdle
        have hpow1 : q ^ (e'' + 1 + 1) = q ^ (e'' + 2) := rfl
        have hsig1 : sigmaPE q (e'' + 1 + 1) = sigmaPE q (e'' + 2) := rfl
        rw [hpow1, hsig1, h2u, Nat.add_mul] at hle50 hab
        have hmul_rhs : s * (q ^ (e'' + 2) + q ^ (e'' + 1) + 1) =
            s * q ^ (e'' + 2) + s * q ^ (e'' + 1) + s := by ring
        have hle_sig := Nat.mul_le_mul_left s hsig2
        rw [hmul_rhs] at hle_sig
        omega
  exact ⟨hlo, hup⟩

def lastE : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, u, s, q, pe, sig =>
    if u * pe < NB then
      let u1 := u * pe
      let s1 := s * sig
      (if 2 * u1 < s1 then
        let D := s1 - 2 * u1
        !(D == 2 || D == 7 || D == 10 || D == 11 || D == 12 || D == 35)
       else true) && lastE f u s q (pe * q) (q * sig + 1)
    else true

theorem lastE_sound : ∀ fuel u s q e pe sig,
    lastE fuel u s q pe sig = true →
    pe = q ^ e → sig = sigmaPE q e → 1 ≤ q →
    ∀ a, e ≤ a → u * q ^ a < NB → 2 * u * q ^ a < s * sigmaPE q a →
      let D := s * sigmaPE q a - 2 * u * q ^ a
      D ≠ 2 ∧ D ≠ 7 ∧ D ≠ 10 ∧ D ≠ 11 ∧ D ≠ 12 ∧ D ≠ 35
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [lastE] at h
  | f + 1, u, s, q, e, pe, sig, h, hpe, hsig, hq, a, hea, hnb, hab => by
    have hle_pe : u * pe < NB := by
      have hpow : q ^ e ≤ q ^ a := Nat.pow_le_pow_right (by omega) hea
      have hmul : u * q ^ e ≤ u * q ^ a := Nat.mul_le_mul_left u hpow
      rw [hpe]
      omega
    unfold lastE at h
    rw [hpe, hsig] at h
    rw [if_pos (by rw [← hpe]; exact hle_pe)] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hea with rfl | hlt
    · have h1 := h.1
      have hab' : 2 * (u * q ^ e) < s * sigmaPE q e := by linarith
      simp only [hab', ↓reduceIte, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        ne_eq] at h1
      have heq2 : 2 * u * q ^ e = 2 * (u * q ^ e) := by ring
      rw [heq2]
      exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
    · exact lastE_sound f u s q (e + 1) (q ^ e * q) (q * sigmaPE q e + 1) h.2
        (by rw [pow_succ]) (sigmaPE_succ_mul q e).symm hq a (by omega) hnb hab

def lastQ : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, u, s, q, qhi =>
    if qhi < q then true
    else
      (if wheelB q then lastE 20 u s q q (q + 1) else true) &&
      lastQ f u s (q + 2) qhi

theorem lastQ_sound : ∀ fuel u s q qhi qt,
    lastQ fuel u s q qhi = true → q ≤ qt → qt ≤ qhi → qt % 2 = q % 2 →
    qt.Prime → 55 ≤ qt → ∀ a, 1 ≤ a → u * qt ^ a < NB → 2 * u * qt ^ a < s * sigmaPE qt a →
      let D := s * sigmaPE qt a - 2 * u * qt ^ a
      D ≠ 2 ∧ D ≠ 7 ∧ D ≠ 10 ∧ D ≠ 11 ∧ D ≠ 12 ∧ D ≠ 35
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by simp [lastQ] at h
  | f + 1, u, s, q, qhi, qt, h, hle, hhi, hpar, hpr, h55, a, ha, hnb, hab => by
    have hnot : ¬ qhi < q := by omega
    unfold lastQ at h
    rw [if_neg hnot] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hw : wheelB q = true := wheelB_of_prime_ge55 hpr h55
      have hle1 := h.1
      rw [if_pos hw] at hle1
      have hsig1 : q + 1 = sigmaPE q 1 := by simp [sigmaPE, Finset.sum_range_succ]; ring
      exact lastE_sound 20 u s q 1 q (q + 1) hle1 (pow_one q).symm hsig1 (by omega)
        a ha hnb hab
    · have hnext : q + 2 ≤ qt := by omega
      have hpar2 : qt % 2 = (q + 2) % 2 := by omega
      exact lastQ_sound f u s (q + 2) qhi qt h.2 hnext hhi hpar2 hpr h55 a ha hnb hab

def chk1Start (u s qlo : ℕ) : ℕ :=
  let delta := 2 * u - s
  let lo0 := if s ≤ 50 then 0 else (s - 50 + delta - 1) / delta
  let qlo' := max qlo lo0
  if qlo' % 2 == 0 then qlo' + 1 else qlo'

def chk1Hi (u s : ℕ) : ℕ :=
  let delta := 2 * u - s
  min ((NB - 1) / u) ((s + delta - 1) / delta)

theorem chk1Start_le {u s qlo q : ℕ} (hlo : qlo ≤ q) (hs : s < 2 * u) (hodd : Odd q)
    (h50 : s ≤ (2 * u - s) * q + 50) :
    chk1Start u s qlo ≤ q ∧ q % 2 = (chk1Start u s qlo) % 2 := by
  set delta : ℕ := 2 * u - s
  have hdelta : 0 < delta := by omega
  have hlo0 : (if s ≤ 50 then 0 else (s - 50 + delta - 1) / delta) ≤ q := by
    split_ifs with hle50
    · omega
    · by_contra hgt
      have hdiv : q + 1 ≤ (s - 50 + delta - 1) / delta := by omega
      have hmul : delta * (q + 1) ≤ s - 50 + delta - 1 := by
        calc delta * (q + 1)
            ≤ delta * ((s - 50 + delta - 1) / delta) := Nat.mul_le_mul_left delta hdiv
          _ ≤ s - 50 + delta - 1 := Nat.mul_div_le _ delta
      have hexp : delta * (q + 1) = delta * q + delta := by ring
      omega
  set m : ℕ := max qlo (if s ≤ 50 then 0 else (s - 50 + delta - 1) / delta)
  have hqlo' : m ≤ q := max_le hlo hlo0
  have hqmod : q % 2 = 1 := Nat.odd_iff.1 hodd
  have hdef_eq : chk1Start u s qlo = if m % 2 == 0 then m + 1 else m := rfl
  rw [hdef_eq]
  by_cases heven : m % 2 = 0
  · have hbeq : (m % 2 == 0) = true := beq_iff_eq.2 heven
    rw [if_pos hbeq]
    have hne : m ≠ q := by omega
    exact ⟨by omega, by omega⟩
  · have hbeq : (m % 2 == 0) = false := beq_false_of_ne heven
    rw [if_neg (by simp [hbeq])]
    exact ⟨hqlo', by omega⟩

theorem le_chk1Hi {u s q : ℕ} (hu : 0 < u) (hs : s < 2 * u) (hnb : u * q < NB)
    (hup : (2 * u - s) * q < 2 * u) : q ≤ chk1Hi u s := by
  set delta : ℕ := 2 * u - s
  have hdelta : 0 < delta := by omega
  simp only [chk1Hi, le_min_iff]
  constructor
  · exact (Nat.le_div_iff_mul_le hu).2 (by rw [mul_comm]; omega)
  · have h2u : s + delta = 2 * u := by omega
    rw [h2u]
    exact (Nat.le_div_iff_mul_le hdelta).2 (by rw [mul_comm]; omega)

def chk1 (u s qlo : ℕ) : Bool :=
  if okB u s then
    lastQ 20 u s (chk1Start u s qlo) (chk1Hi u s)
  else true

def eLoop (next : ℕ → ℕ → ℕ → Bool) (rem : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, u, s, q, pe, sig =>
    if u * pe * (q + 2) ^ rem < NB then
      next (u * pe) (s * sig) (q + 2) &&
      eLoop next rem f u s q (pe * q) (q * sig + 1)
    else true

theorem eLoop_sound (next : ℕ → ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ u s qlo, next u s qlo = true → P u s qlo) :
    ∀ fuel rem u s q e pe sig a,
      eLoop next rem fuel u s q pe sig = true →
      pe = q ^ e → sig = sigmaPE q e → 1 ≤ q → e ≤ a →
      u * q ^ a * (q + 2) ^ rem < NB →
      P (u * q ^ a) (s * sigmaPE q a) (q + 2)
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [eLoop] at h
  | f + 1, rem, u, s, q, e, pe, sig, a, h, hpe, hsig, hq, hea, hnb => by
    have hpow : q ^ e ≤ q ^ a := Nat.pow_le_pow_right hq hea
    have hnb_e : u * q ^ e * (q + 2) ^ rem < NB := by
      have : u * q ^ e * (q + 2) ^ rem ≤ u * q ^ a * (q + 2) ^ rem :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      exact lt_of_le_of_lt this hnb
    unfold eLoop at h
    rw [hpe, hsig, if_pos hnb_e] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hea with rfl | hlt
    · exact hP _ _ _ h.1
    · exact eLoop_sound next P hP f rem u s q (e + 1) (q ^ e * q) (q * sigmaPE q e + 1) a h.2
        (by rw [pow_succ]) (sigmaPE_succ_mul q e).symm hq (by omega) hnb

def qOne (next : ℕ → ℕ → ℕ → Bool) (rem u s q : ℕ) : Bool :=
  if u * q ^ (rem + 1) < NB && okRem u s q (rem + 1) then
    if wheelB q then eLoop next rem 20 u s q q (q + 1) else true
  else true

theorem qOne_sound (next : ℕ → ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ u s qlo, next u s qlo = true → P u s qlo) :
    ∀ rem u s qt a,
      qOne next rem u s qt = true →
      55 ≤ qt → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2) := by
  intro rem u s qt a h h55 hpr ha hnb_q hok_qt hnb_a
  have hcond : (u * qt ^ (rem + 1) < NB && okRem u s qt (rem + 1)) = true := by
    simp [hnb_q, hok_qt]
  unfold qOne at h
  rw [if_pos hcond, if_pos (wheelB_of_prime_ge55 hpr h55)] at h
  have hsig1 : qt + 1 = sigmaPE qt 1 := by simp [sigmaPE, Finset.sum_range_succ]; ring
  exact eLoop_sound next P hP 20 rem u s qt 1 qt (qt + 1) a h
    (pow_one qt).symm hsig1 (by omega) ha hnb_a

def qSub (next : ℕ → ℕ → ℕ → Bool) (rem : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, u, s, q => qOne next rem u s q && qSub next rem k u s (q + 2)

theorem qSub_sound (next : ℕ → ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ u s qlo, next u s qlo = true → P u s qlo) :
    ∀ k rem u s q qt a,
      qSub next rem k u s q = true →
      55 ≤ q → q ≤ qt → qt < q + 2 * k → qt % 2 = q % 2 → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2)
  | 0, _, _, _, _, _, _, _, _, _, hlt, _, _, _, _, _, _ => by omega
  | k + 1, rem, u, s, q, qt, a, h, h55, hle, hlt, hpar, hpr, ha, hnb_q, hok_qt, hnb_a => by
    unfold qSub at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact qOne_sound next P hP rem u s q a h.1 h55 hpr ha hnb_q hok_qt hnb_a
    · exact qSub_sound next P hP k rem u s (q + 2) qt a h.2 (by omega) (by omega)
        (by omega) (by omega) hpr ha hnb_q hok_qt hnb_a

def qLoop (next : ℕ → ℕ → ℕ → Bool) (rem : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, u, s, q =>
    if u * q ^ (rem + 1) < NB && okRem u s q (rem + 1) then
      qSub next rem 8 u s q && qLoop next rem f u s (q + 16)
    else true

theorem qLoop_sound (next : ℕ → ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ u s qlo, next u s qlo = true → P u s qlo) :
    ∀ fuel rem u s q qt a,
      qLoop next rem fuel u s q = true →
      55 ≤ q → q ≤ qt → qt % 2 = q % 2 → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [qLoop] at h
  | f + 1, rem, u, s, q, qt, a, h, h55, hle, hpar, hpr, ha, hnb_q, hok_qt, hnb_a => by
    have hnb_cur : u * q ^ (rem + 1) < NB := by
      have hpow : q ^ (rem + 1) ≤ qt ^ (rem + 1) := Nat.pow_le_pow_left hle _
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) hnb_q
    have hok_cur : okRem u s q (rem + 1) = true := okRem_mono (by omega) hle hok_qt
    have hcond : (u * q ^ (rem + 1) < NB && okRem u s q (rem + 1)) = true := by
      simp [hnb_cur, hok_cur]
    unfold qLoop at h
    rw [if_pos hcond] at h
    simp only [Bool.and_eq_true] at h
    by_cases hwin : qt < q + 16
    · exact qSub_sound next P hP 8 rem u s q qt a h.1 h55 hle hwin hpar hpr ha hnb_q hok_qt hnb_a
    · exact qLoop_sound next P hP f rem u s (q + 16) qt a h.2 (by omega) (by omega)
        (by omega) hpr ha hnb_q hok_qt hnb_a

def chk2 (u s qlo : ℕ) : Bool :=
  if okB u s then qLoop chk1 1 15 u s qlo else true

def chk3 (u s qlo : ℕ) : Bool :=
  if okB u s then qLoop chk2 2 10 u s qlo else true

def okL (u : ℕ) : Bool := u * u < 62 * NB

def qLoopL (next : ℕ → ℕ → ℕ → Bool) (rem : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, u, s, q =>
    if u * q ^ (rem + 1) < NB && okRem u s q (rem + 1) && okL (u * q) then
      qSub next rem 8 u s q && qLoopL next rem f u s (q + 16)
    else true

theorem qLoopL_sound (next : ℕ → ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ u s qlo, next u s qlo = true → P u s qlo)
    (hbig : ∀ u' s' qlo, okL u' = false → P u' s' qlo) :
    ∀ fuel rem u s q qt a,
      qLoopL next rem fuel u s q = true →
      55 ≤ q → q ≤ qt → qt % 2 = q % 2 → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [qLoopL] at h
  | f + 1, rem, u, s, q, qt, a, h, h55, hle, hpar, hpr, ha, hnb_q, hok_qt, hnb_a => by
    by_cases hok_uq : okL (u * q) = true
    · have hnb_cur : u * q ^ (rem + 1) < NB := by
        have hpow : q ^ (rem + 1) ≤ qt ^ (rem + 1) := Nat.pow_le_pow_left hle _
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) hnb_q
      have hok_cur : okRem u s q (rem + 1) = true := okRem_mono (by omega) hle hok_qt
      have hcond : (u * q ^ (rem + 1) < NB && okRem u s q (rem + 1) && okL (u * q)) = true := by
        simp [hnb_cur, hok_cur, hok_uq]
      unfold qLoopL at h
      rw [if_pos hcond] at h
      simp only [Bool.and_eq_true] at h
      by_cases hwin : qt < q + 16
      · exact qSub_sound next P hP 8 rem u s q qt a h.1 h55 hle hwin hpar hpr ha hnb_q hok_qt hnb_a
      · exact qLoopL_sound next P hP hbig f rem u s (q + 16) qt a h.2 (by omega) (by omega)
          (by omega) hpr ha hnb_q hok_qt hnb_a
    · have hok_uqa : okL (u * qt ^ a) = false := by
        simp only [okL, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hok_uq ⊢
        have hqt_le : q ≤ qt ^ a := le_trans hle (Nat.le_self_pow (by omega) qt)
        have hle_u : u * q ≤ u * qt ^ a := Nat.mul_le_mul_left u hqt_le
        exact le_trans hok_uq (Nat.mul_le_mul hle_u hle_u)
      exact hbig _ _ _ hok_uqa

def nodeOK (u s qlo rem : ℕ) : Bool :=
  let thr := max qlo ((s - u - 51) / 54 + 1)
  !(u * thr ^ rem < NB && okRem u s thr rem)

theorem nodeOK_sound {u s qlo q rem : ℕ} (hok : nodeOK u s qlo rem = true)
    (hlo : qlo ≤ q) (hq2 : 2 ≤ q) (hq1 : 2 ≤ qlo)
    (hnb : u * q ^ rem < NB) (hokrem : okRem u s q rem = true) :
    u + 54 * q + 51 ≤ s := by
  by_contra hnot
  have hthr_le : max qlo ((s - u - 51) / 54 + 1) ≤ q := by
    apply max_le hlo
    by_cases hsu : s < u + 51
    · have : s - u - 51 = 0 := by omega
      rw [this]
      omega
    · have hlt : s - u - 51 < 54 * q := by omega
      have hdiv : (s - u - 51) / 54 < q := Nat.div_lt_of_lt_mul hlt
      omega
  set thr : ℕ := max qlo ((s - u - 51) / 54 + 1)
  have hthr_nb : u * thr ^ rem < NB := by
    have : thr ^ rem ≤ q ^ rem := Nat.pow_le_pow_left hthr_le rem
    have : u * thr ^ rem ≤ u * q ^ rem := Nat.mul_le_mul_left u this
    exact lt_of_le_of_lt this hnb
  have hthr_rem : okRem u s thr rem = true :=
    okRem_mono (by omega) hthr_le hokrem
  simp only [nodeOK, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_lt] at hok
  rcases hok with hge | hfalse
  · exact absurd hthr_nb (not_lt.2 hge)
  · rw [hthr_rem] at hfalse
    exact absurd hfalse (by decide)

def lchk1 (u s qlo : ℕ) : Bool :=
  if s < 2 * u then nodeOK u s qlo 1 else true

def lchk2 (u s qlo : ℕ) : Bool :=
  if s < 2 * u then
    nodeOK u s qlo 2 &&
    qLoopL (fun u1 s1 qnext => if okL u1 then lchk1 u1 s1 qnext else true) 1 15 u s qlo
  else true

def lchk3 (u s qlo : ℕ) : Bool :=
  if s < 2 * u then
    nodeOK u s qlo 3 &&
    qLoopL (fun u1 s1 qnext => if okL u1 then lchk2 u1 s1 qnext else true) 2 10 u s qlo
  else true


def uPF (e5 e13 e23 e37 : ℕ) : ℕ := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37
def sPF (e5 e13 e23 e37 : ℕ) : ℕ :=
  4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37

def boxChk (e5 e13 e23 e37 : ℕ) : Bool :=
  let u := uPF e5 e13 e23 e37
  let s := sPF e5 e13 e23 e37
  chk3 u s 55 && (if okL u then lchk3 u s 55 else true)

def expLoop (base : ℕ → ℕ) (step : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, e =>
    if base e < NB then step e && expLoop base step f (e + 1)
    else true

theorem expLoop_sound (base : ℕ → ℕ) (step : ℕ → Bool)
    (hmono : ∀ a b, a ≤ b → base a ≤ base b) :
    ∀ fuel e0 e, expLoop base step fuel e0 = true → e0 ≤ e → base e < NB → step e = true
  | 0, _, _, h, _, _ => by simp [expLoop] at h
  | f + 1, e0, e, h, hle, hnb => by
    have h0 : base e0 < NB := lt_of_le_of_lt (hmono e0 e hle) hnb
    unfold expLoop at h
    rw [if_pos h0] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact h.1
    · exact expLoop_sound base step hmono f (e0 + 1) e h.2 (by omega) hnb

def chkE37 (e5 e13 e23 : ℕ) : Bool :=
  expLoop (fun e37 => uPF e5 e13 e23 e37 * 55 ^ 3) (fun e37 => boxChk e5 e13 e23 e37) 10 1

def chkE23 (e5 e13 : ℕ) : Bool :=
  expLoop (fun e23 => uPF e5 e13 e23 1 * 55 ^ 3) (chkE37 e5 e13) 10 1

def chkE13 (e5 : ℕ) : Bool :=
  expLoop (fun e13 => uPF e5 e13 1 1 * 55 ^ 3) (chkE23 e5) 12 1

theorem chk_seg0 : ([2, 3, 4] : List ℕ).all chkE13 = true := by decide +kernel
theorem chk_seg1 : ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ).all chkE13 = true := by decide +kernel

theorem chk_e5_all :
    ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ).all chkE13 = true := by
  have h0 := chk_seg0
  have h1 := chk_seg1
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h0 h1 ⊢
  exact ⟨h0.1, h0.2.1, h0.2.2, h1⟩

theorem e5_bound_17 : NB ≤ 3 * 5 ^ 17 * 13 * 23 * 37 * 55 ^ 3 := by decide

theorem run_checks_sound {e5 e13 e23 e37 : ℕ}
    (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37)
    (hnb : uPF e5 e13 e23 e37 * 55 ^ 3 < NB) :
    chk3 (uPF e5 e13 e23 e37) (sPF e5 e13 e23 e37) 55 = true ∧
    (if okL (uPF e5 e13 e23 e37) then
      lchk3 (uPF e5 e13 e23 e37) (sPF e5 e13 e23 e37) 55
     else true) = true := by
  have hp5 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5
  have hp13 : 13 ≤ 13 ^ e13 := Nat.le_self_pow (by omega) 13
  have hp23 : 23 ≤ 23 ^ e23 := Nat.le_self_pow (by omega) 23
  have hp37 : 37 ≤ 37 ^ e37 := Nat.le_self_pow (by omega) 37
  have he5_le : e5 ≤ 16 := by
    by_contra hgt
    have hp5_17 : 5 ^ 17 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uPF e5 e13 e23 e37 * 55 ^ 3 := by
      calc NB ≤ 3 * 5 ^ 17 * 13 * 23 * 37 * 55 ^ 3 := e5_bound_17
        _ ≤ 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 55 ^ 3 := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have hmem5 : e5 ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have h13 : chkE13 e5 = true := List.all_eq_true.1 chk_e5_all e5 hmem5
  have hnb13 : uPF e5 e13 1 1 * 55 ^ 3 < NB := by
    have hle : uPF e5 e13 1 1 * 55 ^ 3 ≤ uPF e5 e13 e23 e37 * 55 ^ 3 := by
      dsimp [uPF]; gcongr
    exact lt_of_le_of_lt hle hnb
  have h23 : chkE23 e5 e13 = true :=
    expLoop_sound (fun x => uPF e5 x 1 1 * 55 ^ 3) (chkE23 e5)
      (fun a b hab => by dsimp [uPF]; (gcongr; decide)) 12 1 e13 h13 he13 hnb13
  have hnb23 : uPF e5 e13 e23 1 * 55 ^ 3 < NB := by
    have hle : uPF e5 e13 e23 1 * 55 ^ 3 ≤ uPF e5 e13 e23 e37 * 55 ^ 3 := by
      dsimp [uPF]; gcongr
    exact lt_of_le_of_lt hle hnb
  have h37 : chkE37 e5 e13 e23 = true :=
    expLoop_sound (fun x => uPF e5 e13 x 1 * 55 ^ 3) (chkE37 e5 e13)
      (fun a b hab => by dsimp [uPF]; (gcongr; decide)) 10 1 e23 h23 he23 hnb23
  have hbox : boxChk e5 e13 e23 e37 = true :=
    expLoop_sound (fun x => uPF e5 e13 e23 x * 55 ^ 3) (boxChk e5 e13 e23)
      (fun a b hab => by dsimp [uPF]; (gcongr; decide)) 10 1 e37 h37 he37 hnb
  simp only [boxChk, Bool.and_eq_true] at hbox
  exact hbox

theorem deep_noFail {u s q : ℕ} (hq55 : 55 ≤ q)
    (hinv : 19 * u ≤ 10 * s) (huq : u * q < NB) (hlarge : 62 * NB ≤ u * u) :
    u + 54 * q + 51 ≤ s := by
  by_contra hnot
  have hsle : s ≤ u + 54 * q + 50 := by omega
  have h9 : 9 * u ≤ 540 * q + 500 := by omega
  have h62q : 62 * q < u := by
    by_contra hle
    have h1 : u ≤ 62 * q := by omega
    have h2 : u * u ≤ 62 * (u * q) := by nlinarith
    have h3 : 62 * (u * q) < 62 * NB := Nat.mul_lt_mul_of_pos_left huq (by decide)
    omega
  omega

theorem inv_525 {e5 : ℕ} (he5 : 2 ≤ e5) : 31 * 5 ^ e5 ≤ 25 * sigmaPE 5 e5 := by
  have heq : e5 = 2 + (e5 - 2) := by omega
  rw [heq]
  induction (e5 - 2) with
  | zero => decide
  | succ k ih =>
    rw [← add_assoc, pow_succ', sigmaPE_succ_mul 5 (2 + k)]
    nlinarith

theorem inv_p_ge1 {p e : ℕ} (_hp : 2 ≤ p) (he : 1 ≤ e) : (p + 1) * p ^ e ≤ p * sigmaPE p e := by
  have heq : e = 1 + (e - 1) := by omega
  rw [heq]
  induction (e - 1) with
  | zero =>
    have hs1 : sigmaPE p 1 = p + 1 := by simp [sigmaPE, Finset.sum_range_succ]; ring
    rw [hs1, pow_one]
    exact le_of_eq (by ring)
  | succ k ih =>
    rw [← add_assoc, pow_succ', sigmaPE_succ_mul p (1 + k)]
    nlinarith

theorem okB_of_prefix {M s K n D : ℕ} (hn_eq : n = M * K) (hcop : M.Coprime K)
    (hM308 : M.Coprime 308) (hsM : s = sumDivs M)
    (hdefM : s < 2 * M) (hsn : sumDivs n = 2 * n + D)
    (hD : D = 2 ∨ D = 7 ∨ D = 10 ∨ D = 11 ∨ D = 12 ∨ D = 35) :
    okB M s = true := by
  have hsdvd : s ∣ sumDivs n := by
    rw [hsM, hn_eq, sumDivs_mul_coprime hcop]
    exact dvd_mul_right _ _
  have hMdvd : M ∣ n := by rw [hn_eq]; exact dvd_mul_right _ _
  have hD_dvd : D ∣ 15 * 308 := by
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hg_dvd : Nat.gcd s M = 1 ∨ Nat.gcd s M = 3 ∨ Nat.gcd s M = 5 := by
    set g := Nat.gcd s M
    have hgs : g ∣ s := Nat.gcd_dvd_left s M
    have hgM : g ∣ M := Nat.gcd_dvd_right s M
    have hgsn : g ∣ sumDivs n := dvd_trans hgs hsdvd
    have hg2n : g ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans hgM hMdvd) 2
    have hgD : g ∣ D := (Nat.dvd_add_right hg2n).1 (by rw [← hsn]; exact hgsn)
    have hg_mul : g ∣ 15 * 308 := dvd_trans hgD hD_dvd
    have hg_cop : g.Coprime 308 := hM308.coprime_dvd_left hgM
    have hg15 : g ∣ 15 := hg_cop.dvd_of_dvd_mul_right hg_mul
    have hnot15 : ¬ 15 ∣ g := by
      intro h15
      have h15D : 15 ∣ D := dvd_trans h15 hgD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h15D <;> decide
    have hgle : g ≤ 15 := Nat.le_of_dvd (by decide) hg15
    have hne15 : g ≠ 15 := fun h => hnot15 (h ▸ dvd_rfl)
    interval_cases g <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact absurd rfl hne15
      | exact absurd hg15 (by decide)
  simp only [okB, fastGcd_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  rcases hg_dvd with h1 | h3 | h5
  · exact ⟨hdefM, Or.inl (Or.inl h1)⟩
  · exact ⟨hdefM, Or.inl (Or.inr h3)⟩
  · exact ⟨hdefM, Or.inr h5⟩

end OddWeird470C363

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hprimes, hpair⟩ n hlt hw hdef
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hxs
  rcases hxs with ⟨hx0, hx1, hx2, hx3, hx4⟩
  rcases x0 with ⟨p0, e0⟩
  rcases x1 with ⟨p1, e5⟩
  rcases x2 with ⟨p2, e13⟩
  rcases x3 with ⟨p3, e23⟩
  rcases x4 with ⟨p4, e37⟩
  dsimp at hx0 hx1 hx2 hx3 hx4
  rcases hx0 with ⟨_, rfl, _, rfl⟩
  rcases hx1 with ⟨_, rfl, he5⟩
  rcases hx2 with ⟨_, rfl, he13⟩
  rcases hx3 with ⟨_, rfl, he23⟩
  rcases hx4 with ⟨_, rfl, he37⟩
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hys_len
  rcases y1 with ⟨q1, a1⟩
  rcases y2 with ⟨q2, a2⟩
  rcases y3 with ⟨q3, a3⟩
  dsimp [List.foldr] at hys_fold
  rcases hys_fold with ⟨hq1_55, hq1_2, hq1_pr, hq1_odd, ha1,
    hq2_le, hq2_2, hq2_pr, hq2_odd, ha2, hq3_le, hq3_2, hq3_pr, hq3_odd, ha3, _⟩
  set u0 : ℕ := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37
  set u1 : ℕ := u0 * q1 ^ a1
  set u2 : ℕ := u1 * q2 ^ a2
  have hn_eq : n = u2 * q3 ^ a3 := by
    simp only [n, u2, u1, u0, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  have hp5 : (5 : ℕ).Prime := by decide
  have hp13 : (13 : ℕ).Prime := by decide
  have hp23 : (23 : ℕ).Prime := by decide
  have hp37 : (37 : ℕ).Prime := by decide
  have hu0_pos : 0 < u0 := by dsimp [u0]; positivity
  have hu1_pos : 0 < u1 := Nat.mul_pos hu0_pos (pow_pos hq1_pr.pos a1)
  have hu2_pos : 0 < u2 := Nat.mul_pos hu1_pos (pow_pos hq2_pr.pos a2)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hu2_pos (pow_pos hq3_pr.pos a3)
  have hq2_55 : 55 ≤ q2 := le_trans hq1_55 (le_trans (Nat.le_add_right q1 2) hq2_le)
  have hq3_55 : 55 ≤ q3 := le_trans hq2_55 (le_trans (Nat.le_add_right q2 2) hq3_le)
  have hcop_q : ∀ {q : ℕ}, q.Prime → 55 ≤ q → ¬ q ∣ u0 := by
    intro q hq h55 hd
    rcases hq.dvd_mul.1 hd with h3 | h37
    · rcases hq.dvd_mul.1 h3 with h2 | h23
      · rcases hq.dvd_mul.1 h2 with h1 | h13
        · rcases hq.dvd_mul.1 h1 with h3p | h5p
          · exact absurd (le_trans h55 (Nat.le_of_dvd (by decide) h3p)) (by decide)
          · exact absurd (le_trans h55 (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h5p))) (by decide)
        · exact absurd (le_trans h55 (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h13))) (by decide)
      · exact absurd (le_trans h55 (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h23))) (by decide)
    · exact absurd (le_trans h55 (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h37))) (by decide)
  have hq1_nd : ¬ q1 ∣ u0 := hcop_q hq1_pr hq1_55
  have hq2_nd : ¬ q2 ∣ u1 := by
    intro hd
    rcases hq2_pr.dvd_mul.1 hd with hu0d | hq1d
    · exact hcop_q hq2_pr hq2_55 hu0d
    · rcases hq1_pr.eq_one_or_self_of_dvd q2 (hq2_pr.dvd_of_dvd_pow hq1d) with h1 | hqeq
      · exact hq2_pr.ne_one h1
      · exact (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hq2_le).ne' hqeq
  have hq3_nd : ¬ q3 ∣ u2 := by
    intro hd
    rcases hq3_pr.dvd_mul.1 hd with hu1d | hq2d
    · rcases hq3_pr.dvd_mul.1 hu1d with hu0d | hq1d
      · exact hcop_q hq3_pr hq3_55 hu0d
      · rcases hq1_pr.eq_one_or_self_of_dvd q3 (hq3_pr.dvd_of_dvd_pow hq1d) with h1 | hqeq
        · exact hq3_pr.ne_one h1
        · exact (lt_trans (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hq2_le)
            (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hq3_le)).ne' hqeq
    · rcases hq2_pr.eq_one_or_self_of_dvd q3 (hq3_pr.dvd_of_dvd_pow hq2d) with h1 | hqeq
      · exact hq3_pr.ne_one h1
      · exact (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hq3_le).ne' hqeq
  have hs0_eq : OddWeird470C363.sumDivs u0 = OddWeird470C363.sPF e5 e13 e23 e37 := by
    have hc3_5 : (3 : ℕ).Coprime (5 ^ e5) := Nat.Coprime.pow_right e5 (by decide)
    have hc35_13 : (3 * 5 ^ e5).Coprime (13 ^ e13) :=
      Nat.Coprime.pow_right e13 (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left e5 (by decide)))
    have hc3513_23 : (3 * 5 ^ e5 * 13 ^ e13).Coprime (23 ^ e23) :=
      Nat.Coprime.pow_right e23 (((by decide : (3 : ℕ).Coprime 23).mul_left (Nat.Coprime.pow_left e5 (by decide : (5 : ℕ).Coprime 23))).mul_left (Nat.Coprime.pow_left e13 (by decide : (13 : ℕ).Coprime 23)))
    have hc_37 : (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23).Coprime (37 ^ e37) :=
      Nat.Coprime.pow_right e37 ((((by decide : (3 : ℕ).Coprime 37).mul_left (Nat.Coprime.pow_left e5 (by decide : (5 : ℕ).Coprime 37))).mul_left (Nat.Coprime.pow_left e13 (by decide : (13 : ℕ).Coprime 37))).mul_left (Nat.Coprime.pow_left e23 (by decide : (23 : ℕ).Coprime 37)))
    dsimp only [u0, OddWeird470C363.sPF]
    rw [OddWeird470C363.sumDivs_mul_coprime hc_37, OddWeird470C363.sumDivs_mul_coprime hc3513_23,
        OddWeird470C363.sumDivs_mul_coprime hc35_13, OddWeird470C363.sumDivs_mul_coprime hc3_5]
    have h3 : OddWeird470C363.sumDivs 3 = 4 := by decide
    rw [h3, OddWeird470C363.sumDivs_prime_pow hp5 e5, OddWeird470C363.sumDivs_prime_pow hp13 e13,
        OddWeird470C363.sumDivs_prime_pow hp23 e23, OddWeird470C363.sumDivs_prime_pow hp37 e37]
  set s0 : ℕ := OddWeird470C363.sumDivs u0
  set s1 : ℕ := OddWeird470C363.sumDivs u1
  set s2 : ℕ := OddWeird470C363.sumDivs u2
  have hs1_eq : s1 = s0 * OddWeird470C363.sigmaPE q1 a1 := OddWeird470C363.sumDivs_mul_prime_pow hq1_pr hq1_nd
  have hs2_eq : s2 = s1 * OddWeird470C363.sigmaPE q2 a2 := OddWeird470C363.sumDivs_mul_prime_pow hq2_pr hq2_nd
  have hsn_eq : OddWeird470C363.sumDivs n = s2 * OddWeird470C363.sigmaPE q3 a3 := by
    rw [hn_eq]; exact OddWeird470C363.sumDivs_mul_prime_pow hq3_pr hq3_nd
  have hinv0 : 19 * u0 ≤ 10 * s0 := by
    rw [hs0_eq]
    have h5 := OddWeird470C363.inv_525 he5
    have h13 := OddWeird470C363.inv_p_ge1 (by decide : 2 ≤ 13) he13
    have h23 := OddWeird470C363.inv_p_ge1 (by decide : 2 ≤ 23) he23
    have h37 := OddWeird470C363.inv_p_ge1 (by decide : 2 ≤ 37) he37
    have hprod : 19 * (3 * 25 * 13 * 23 * 37) ≤ 10 * (4 * 31 * 14 * 24 * 38) := by decide
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h13) h23) h37
    dsimp only [u0, OddWeird470C363.sPF]
    have hleft : (19 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37)) * (25 * 13 * 23 * 37) ≤
        (10 * (4 * OddWeird470C363.sigmaPE 5 e5 * OddWeird470C363.sigmaPE 13 e13 *
          OddWeird470C363.sigmaPE 23 e23 * OddWeird470C363.sigmaPE 37 e37)) * (25 * 13 * 23 * 37) := by
      calc (19 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37)) * (25 * 13 * 23 * 37)
          = (19 * (3 * 25 * 13 * 23 * 37)) * (5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37) := by ring
        _ ≤ (10 * (4 * 31 * 14 * 24 * 38)) * (5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37) :=
          Nat.mul_le_mul_right _ hprod
        _ = (10 * 4) * ((31 * 5 ^ e5) * ((13 + 1) * 13 ^ e13) * ((23 + 1) * 23 ^ e23) * ((37 + 1) * 37 ^ e37)) := by ring
        _ ≤ (10 * 4) * ((25 * OddWeird470C363.sigmaPE 5 e5) * (13 * OddWeird470C363.sigmaPE 13 e13) *
            (23 * OddWeird470C363.sigmaPE 23 e23) * (37 * OddWeird470C363.sigmaPE 37 e37)) := Nat.mul_le_mul_left _ hmul
        _ = (10 * (4 * OddWeird470C363.sigmaPE 5 e5 * OddWeird470C363.sigmaPE 13 e13 *
            OddWeird470C363.sigmaPE 23 e23 * OddWeird470C363.sigmaPE 37 e37)) * (25 * 13 * 23 * 37) := by ring
    exact Nat.le_of_mul_le_mul_right hleft (by decide)
  have hinv1 : 19 * u1 ≤ 10 * s1 := by
    rw [hs1_eq]
    calc 19 * (u0 * q1 ^ a1) = (19 * u0) * q1 ^ a1 := by ring
      _ ≤ (10 * s0) * OddWeird470C363.sigmaPE q1 a1 := Nat.mul_le_mul hinv0 (OddWeird470C363.pow_le_sigmaPE q1 a1)
      _ = 10 * (s0 * OddWeird470C363.sigmaPE q1 a1) := by ring
  have hinv2 : 19 * u2 ≤ 10 * s2 := by
    rw [hs2_eq]
    calc 19 * (u1 * q2 ^ a2) = (19 * u1) * q2 ^ a2 := by ring
      _ ≤ (10 * s1) * OddWeird470C363.sigmaPE q2 a2 := Nat.mul_le_mul hinv1 (OddWeird470C363.pow_le_sigmaPE q2 a2)
      _ = 10 * (s1 * OddWeird470C363.sigmaPE q2 a2) := by ring
  have hdef0 : s0 < 2 * u0 := by
    have hmem : u0 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact ⟨q1 ^ a1 * q2 ^ a2 * q3 ^ a3, by dsimp [u2, u1]; ring⟩
      · have h1 : 55 ≤ q1 ^ a1 := le_trans hq1_55 (Nat.le_self_pow ha1.ne' q1)
        have h13 : 55 ≤ q1 ^ a1 * q2 ^ a2 * q3 ^ a3 :=
          le_trans (le_trans h1 (Nat.le_mul_of_pos_right _ (pow_pos hq2_pr.pos a2)))
            (Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3))
        rw [hn_eq]
        calc u0 = u0 * 1 := (mul_one u0).symm
          _ < u0 * (q1 ^ a1 * q2 ^ a2 * q3 ^ a3) := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (by decide : 1 < 55) h13) hu0_pos
          _ = u2 * q3 ^ a3 := by dsimp [u2, u1]; ring
    have hd := hdef u0 hmem; change OddWeird470C363.sumProp u0 < u0 at hd
    dsimp only [s0]; rw [OddWeird470C363.sumDivs_eq_sumProp_add u0]
    calc OddWeird470C363.sumProp u0 + u0 < u0 + u0 := Nat.add_lt_add_right hd u0
      _ = 2 * u0 := (two_mul u0).symm
  have hdef1 : s1 < 2 * u1 := by
    have hmem : u1 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact ⟨q2 ^ a2 * q3 ^ a3, by dsimp [u2]; ring⟩
      · have h2 : 55 ≤ q2 ^ a2 := le_trans hq2_55 (Nat.le_self_pow ha2.ne' q2)
        have h23 : 55 ≤ q2 ^ a2 * q3 ^ a3 := le_trans h2 (Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3))
        rw [hn_eq]
        calc u1 = u1 * 1 := (mul_one u1).symm
          _ < u1 * (q2 ^ a2 * q3 ^ a3) := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (by decide : 1 < 55) h23) hu1_pos
          _ = u2 * q3 ^ a3 := by dsimp [u2]; ring
    have hd := hdef u1 hmem; change OddWeird470C363.sumProp u1 < u1 at hd
    dsimp only [s1]; rw [OddWeird470C363.sumDivs_eq_sumProp_add u1]
    calc OddWeird470C363.sumProp u1 + u1 < u1 + u1 := Nat.add_lt_add_right hd u1
      _ = 2 * u1 := (two_mul u1).symm
  have hdef2 : s2 < 2 * u2 := by
    have hmem : u2 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact dvd_mul_right u2 _
      · have hgt : 1 < q3 ^ a3 := lt_of_lt_of_le (by decide : 1 < 55) (le_trans hq3_55 (Nat.le_self_pow ha3.ne' q3))
        rw [hn_eq]
        calc u2 = u2 * 1 := (mul_one u2).symm
          _ < u2 * q3 ^ a3 := Nat.mul_lt_mul_of_pos_left hgt hu2_pos
    have hd := hdef u2 hmem; change OddWeird470C363.sumProp u2 < u2 at hd
    dsimp only [s2]; rw [OddWeird470C363.sumDivs_eq_sumProp_add u2]
    calc OddWeird470C363.sumProp u2 + u2 < u2 + u2 := Nat.add_lt_add_right hd u2
      _ = 2 * u2 := (two_mul u2).symm
  have hn_lt_NB : n < OddWeird470C363.NB := hlt
  have hu0_55 : u0 * 55 ^ 3 < OddWeird470C363.NB := by
    have h1 : 55 ≤ q1 ^ a1 := le_trans hq1_55 (Nat.le_self_pow ha1.ne' q1)
    have h2 : 55 ≤ q2 ^ a2 := le_trans hq2_55 (Nat.le_self_pow ha2.ne' q2)
    have h3 : 55 ≤ q3 ^ a3 := le_trans hq3_55 (Nat.le_self_pow ha3.ne' q3)
    have : u0 * 55 ^ 3 ≤ n := by
      rw [hn_eq]; dsimp only [u2, u1]
      calc u0 * 55 ^ 3 = u0 * 55 * 55 * 55 := by ring
        _ ≤ u0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u0 h1) h2) h3
    exact lt_of_le_of_lt this hlt
  have hchecks := OddWeird470C363.run_checks_sound he5 he13 he23 he37 (by dsimp [u0, OddWeird470C363.uPF] at hu0_55 ⊢; exact hu0_55)
  have hchk3 : OddWeird470C363.chk3 u0 s0 55 = true := by simpa only [u0, s0, hs0_eq, OddWeird470C363.uPF] using hchecks.1
  have hlchk3_if : (if OddWeird470C363.okL u0 then OddWeird470C363.lchk3 u0 s0 55 else true) = true := by
    have h2 := hchecks.2
    dsimp only [OddWeird470C363.uPF] at h2
    rw [← hs0_eq] at h2
    dsimp only [u0]
    exact h2
  set D : ℕ := OddWeird470C363.sumProp n - n
  have hab_n : 2 * n < OddWeird470C363.sumDivs n := by
    rw [OddWeird470C363.sumDivs_eq_sumProp_add n]
    calc 2 * n = n + n := two_mul n
      _ < OddWeird470C363.sumProp n + n := Nat.add_lt_add_right hw.1 n
  have hD_eq : OddWeird470C363.sumDivs n = 2 * n + D := by
    have hle : n ≤ OddWeird470C363.sumProp n := le_of_lt hw.1
    rw [OddWeird470C363.sumDivs_eq_sumProp_add n]; dsimp only [D]
    calc OddWeird470C363.sumProp n + n = (n + (OddWeird470C363.sumProp n - n)) + n := by rw [Nat.add_sub_of_le hle]
      _ = 2 * n + (OddWeird470C363.sumProp n - n) := by ring
  have h3_0 : 3 ∣ u0 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _) _
  have h3_1 : 3 ∣ u1 := dvd_mul_of_dvd_left h3_0 _
  have h3_2 : 3 ∣ u2 := dvd_mul_of_dvd_left h3_1 _
  have hy3 : OddWeird470C363.ysPred [(q1, a1), (q2, a2), (q3, a3)] q1 :=
    ⟨le_rfl, hq1_2, hq1_pr, hq1_odd, ha1,
      ⟨hq2_le, hq2_2, hq2_pr, hq2_odd, ha2, ⟨hq3_le, hq3_2, hq3_pr, hq3_odd, ha3, trivial⟩⟩⟩
  have hy2 : OddWeird470C363.ysPred [(q2, a2), (q3, a3)] q2 :=
    ⟨le_rfl, hq2_2, hq2_pr, hq2_odd, ha2, ⟨hq3_le, hq3_2, hq3_pr, hq3_odd, ha3, trivial⟩⟩
  have hokrem3 : OddWeird470C363.okRem u0 s0 q1 3 = true := by
    have hp_eq : OddWeird470C363.prodP [(q1, a1), (q2, a2), (q3, a3)] = q1 ^ a1 * q2 ^ a2 * q3 ^ a3 := by
      simp [OddWeird470C363.prodP]; ring
    have hs_eq : OddWeird470C363.prodS [(q1, a1), (q2, a2), (q3, a3)] =
        OddWeird470C363.sigmaPE q1 a1 * OddWeird470C363.sigmaPE q2 a2 * OddWeird470C363.sigmaPE q3 a3 := by
      simp [OddWeird470C363.prodS]; ring
    have hab3 : 2 * (u0 * OddWeird470C363.prodP [(q1, a1), (q2, a2), (q3, a3)]) <
        s0 * OddWeird470C363.prodS [(q1, a1), (q2, a2), (q3, a3)] := by
      rw [hp_eq, hs_eq]
      have hp_eq' : u0 * (q1 ^ a1 * q2 ^ a2 * q3 ^ a3) = n := by rw [hn_eq]; dsimp [u2, u1]; ring
      have hs_eq' : s0 * (OddWeird470C363.sigmaPE q1 a1 * OddWeird470C363.sigmaPE q2 a2 * OddWeird470C363.sigmaPE q3 a3) = OddWeird470C363.sumDivs n := by
        rw [hsn_eq, hs2_eq, hs1_eq]; ring
      rw [hp_eq', hs_eq']; exact hab_n
    exact OddWeird470C363.okRem_of_abundant (le_trans (by decide : 2 ≤ 55) hq1_55) hy3 hab3
  have hokrem2 : OddWeird470C363.okRem u1 s1 q2 2 = true := by
    have hp_eq : OddWeird470C363.prodP [(q2, a2), (q3, a3)] = q2 ^ a2 * q3 ^ a3 := by simp [OddWeird470C363.prodP]
    have hs_eq : OddWeird470C363.prodS [(q2, a2), (q3, a3)] = OddWeird470C363.sigmaPE q2 a2 * OddWeird470C363.sigmaPE q3 a3 := by
      simp [OddWeird470C363.prodS]
    have hab2 : 2 * (u1 * OddWeird470C363.prodP [(q2, a2), (q3, a3)]) < s1 * OddWeird470C363.prodS [(q2, a2), (q3, a3)] := by
      rw [hp_eq, hs_eq]
      have hp_eq' : u1 * (q2 ^ a2 * q3 ^ a3) = n := by rw [hn_eq]; dsimp [u2]; ring
      have hs_eq' : s1 * (OddWeird470C363.sigmaPE q2 a2 * OddWeird470C363.sigmaPE q3 a3) = OddWeird470C363.sumDivs n := by
        rw [hsn_eq, hs2_eq]; ring
      rw [hp_eq', hs_eq']; exact hab_n
    exact OddWeird470C363.okRem_of_abundant (le_trans (by decide : 2 ≤ 55) hq2_55) hy2 hab2
  have hu0_q1_3 : u0 * q1 ^ 3 < OddWeird470C363.NB := by
    have hq1_le1 : q1 ≤ q1 ^ a1 := Nat.le_self_pow ha1.ne' q1
    have hq2_le1 : q1 ≤ q2 ^ a2 := le_trans (le_trans (Nat.le_add_right q1 2) hq2_le) (Nat.le_self_pow ha2.ne' q2)
    have hq3_le1 : q1 ≤ q3 ^ a3 := le_trans (le_trans (Nat.le_add_right q1 2) (le_trans hq2_le (le_trans (Nat.le_add_right q2 2) hq3_le))) (Nat.le_self_pow ha3.ne' q3)
    have : u0 * q1 ^ 3 ≤ n := by
      rw [hn_eq]; dsimp [u2, u1]
      calc u0 * q1 ^ 3 = u0 * q1 * q1 * q1 := by ring
        _ ≤ u0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u0 hq1_le1) hq2_le1) hq3_le1
    exact lt_of_le_of_lt this hlt
  have hu0_a1_q12 : u0 * q1 ^ a1 * (q1 + 2) ^ 2 < OddWeird470C363.NB := by
    have hq2_le1 : q1 + 2 ≤ q2 ^ a2 := le_trans hq2_le (Nat.le_self_pow ha2.ne' q2)
    have hq3_le1 : q1 + 2 ≤ q3 ^ a3 := le_trans hq2_le (le_trans (Nat.le_add_right q2 2) (le_trans hq3_le (Nat.le_self_pow ha3.ne' q3)))
    have : u0 * q1 ^ a1 * (q1 + 2) ^ 2 ≤ n := by
      rw [hn_eq]; dsimp [u2, u1]
      calc u0 * q1 ^ a1 * (q1 + 2) ^ 2 = (u0 * q1 ^ a1) * (q1 + 2) * (q1 + 2) := by ring
        _ ≤ (u0 * q1 ^ a1) * q2 ^ a2 * q3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq2_le1) hq3_le1
    exact lt_of_le_of_lt this hlt
  have hu1_q2_2 : u1 * q2 ^ 2 < OddWeird470C363.NB := by
    have hq2_le1 : q2 ≤ q2 ^ a2 := Nat.le_self_pow ha2.ne' q2
    have hq3_le1 : q2 ≤ q3 ^ a3 := le_trans (le_trans (Nat.le_add_right q2 2) hq3_le) (Nat.le_self_pow ha3.ne' q3)
    have : u1 * q2 ^ 2 ≤ n := by
      rw [hn_eq]; dsimp [u2]
      calc u1 * q2 ^ 2 = u1 * q2 * q2 := by ring
        _ ≤ u1 * q2 ^ a2 * q3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left u1 hq2_le1) hq3_le1
    exact lt_of_le_of_lt this hlt
  have hu1_a2_q21 : u1 * q2 ^ a2 * (q2 + 2) ^ 1 < OddWeird470C363.NB := by
    have hq3_le1 : q2 + 2 ≤ q3 ^ a3 := le_trans hq3_le (Nat.le_self_pow ha3.ne' q3)
    have : u1 * q2 ^ a2 * (q2 + 2) ^ 1 ≤ n := by rw [hn_eq, pow_one]; dsimp [u2]; exact Nat.mul_le_mul_left _ hq3_le1
    exact lt_of_le_of_lt this hlt
  have hu2_q3 : u2 * q3 < OddWeird470C363.NB := by
    have hq3_le1 : q3 ≤ q3 ^ a3 := Nat.le_self_pow ha3.ne' q3
    have : u2 * q3 ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_left u2 hq3_le1
    exact lt_of_le_of_lt this hlt
  by_cases h51 : 51 ≤ D
  · have hcov0 : OddWeird470C363.Cov u0 := OddWeird470C363.cov_slot_prefix he5 he13 he23 he37
    have hnoFail0 : u0 + 54 * q1 + 51 ≤ s0 := by
      by_cases hok0 : OddWeird470C363.okL u0 = true
      · simp only [hok0, ↓reduceIte, OddWeird470C363.lchk3, hdef0, Bool.and_eq_true] at hlchk3_if
        exact OddWeird470C363.nodeOK_sound hlchk3_if.1 hq1_55 (le_trans (by decide : 2 ≤ 55) hq1_55) (by decide) hu0_q1_3 hokrem3
      · simp only [OddWeird470C363.okL, decide_eq_true_eq, not_lt] at hok0
        have hu0q1 : u0 * q1 < OddWeird470C363.NB := by
          have : u0 * q1 ≤ n := by
            rw [hn_eq]; dsimp [u2, u1]
            have h1 : q1 ≤ q1 ^ a1 := Nat.le_self_pow ha1.ne' q1
            have h2 : 1 ≤ q2 ^ a2 := Nat.one_le_pow a2 q2 hq2_pr.pos
            have h3 : 1 ≤ q3 ^ a3 := Nat.one_le_pow a3 q3 hq3_pr.pos
            calc u0 * q1 = u0 * q1 * 1 * 1 := by ring
              _ ≤ u0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u0 h1) h2) h3
          exact lt_of_le_of_lt this hlt
        exact OddWeird470C363.deep_noFail hq1_55 hinv0 hu0q1 hok0
    have hbig0 : 54 * q1 + 51 ≤ OddWeird470C363.sumProp u0 := by
      have : (54 * q1 + 51) + u0 ≤ OddWeird470C363.sumProp u0 + u0 := by
        rw [← OddWeird470C363.sumDivs_eq_sumProp_add u0]
        calc (54 * q1 + 51) + u0 = u0 + 54 * q1 + 51 := by ring
          _ ≤ s0 := hnoFail0
      exact Nat.le_of_add_le_add_right this
    have hcov1 : OddWeird470C363.Cov u1 := OddWeird470C363.cov_qlift hq1_pr (le_trans (by decide : 37 ≤ 55) hq1_55) hq1_nd h3_0 hu0_pos hcov0 hbig0 a1
    have hlchk2_if : (if OddWeird470C363.okL u1 then OddWeird470C363.lchk2 u1 s1 (q1 + 2) else true) = true := by
      by_cases hok0 : OddWeird470C363.okL u0 = true
      · simp only [hok0, ↓reduceIte, OddWeird470C363.lchk3, hdef0, Bool.and_eq_true] at hlchk3_if
        have hqloop := OddWeird470C363.qLoopL_sound
          (fun u s qlo => if OddWeird470C363.okL u then OddWeird470C363.lchk2 u s qlo else true)
          (fun u s qlo => (if OddWeird470C363.okL u then OddWeird470C363.lchk2 u s qlo else true) = true)
          (fun _ _ _ h => h) (fun _ _ _ h => by simp [h])
          10 2 u0 s0 55 q1 a1 hlchk3_if.2 le_rfl hq1_55
          (by rw [Nat.odd_iff.1 hq1_odd]) hq1_pr ha1 hu0_q1_3 hokrem3 hu0_a1_q12
        simpa [u1, hs1_eq] using hqloop
      · simp only [OddWeird470C363.okL, decide_eq_true_eq, not_lt] at hok0
        have hok1_f : OddWeird470C363.okL u1 = false := by
          simp only [OddWeird470C363.okL, decide_eq_false_iff_not, not_lt]
          have : u0 ≤ u1 := Nat.le_mul_of_pos_right u0 (pow_pos hq1_pr.pos a1)
          exact le_trans hok0 (Nat.mul_le_mul this this)
        simp [hok1_f]
    have hnoFail1 : u1 + 54 * q2 + 51 ≤ s1 := by
      by_cases hok1 : OddWeird470C363.okL u1 = true
      · simp only [hok1, ↓reduceIte, OddWeird470C363.lchk2, hdef1, Bool.and_eq_true] at hlchk2_if
        exact OddWeird470C363.nodeOK_sound hlchk2_if.1 hq2_le (le_trans (by decide : 2 ≤ 55) hq2_55) (Nat.le_add_left 2 q1) hu1_q2_2 hokrem2
      · simp only [OddWeird470C363.okL, decide_eq_true_eq, not_lt] at hok1
        have hu1q2 : u1 * q2 < OddWeird470C363.NB := by
          have : u1 * q2 ≤ n := by
            rw [hn_eq]; dsimp [u2]
            have h2 : q2 ≤ q2 ^ a2 := Nat.le_self_pow ha2.ne' q2
            have h3 : 1 ≤ q3 ^ a3 := Nat.one_le_pow a3 q3 hq3_pr.pos
            calc u1 * q2 = u1 * q2 * 1 := by ring
              _ ≤ u1 * q2 ^ a2 * q3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left u1 h2) h3
          exact lt_of_le_of_lt this hlt
        exact OddWeird470C363.deep_noFail hq2_55 hinv1 hu1q2 hok1
    have hbig1 : 54 * q2 + 51 ≤ OddWeird470C363.sumProp u1 := by
      have : (54 * q2 + 51) + u1 ≤ OddWeird470C363.sumProp u1 + u1 := by
        rw [← OddWeird470C363.sumDivs_eq_sumProp_add u1]
        calc (54 * q2 + 51) + u1 = u1 + 54 * q2 + 51 := by ring
          _ ≤ s1 := hnoFail1
      exact Nat.le_of_add_le_add_right this
    have hcov2 : OddWeird470C363.Cov u2 := OddWeird470C363.cov_qlift hq2_pr (le_trans (by decide : 37 ≤ 55) hq2_55) hq2_nd h3_1 hu1_pos hcov1 hbig1 a2
    have hlchk1_if : (if OddWeird470C363.okL u2 then OddWeird470C363.lchk1 u2 s2 (q2 + 2) else true) = true := by
      by_cases hok1 : OddWeird470C363.okL u1 = true
      · simp only [hok1, ↓reduceIte, OddWeird470C363.lchk2, hdef1, Bool.and_eq_true] at hlchk2_if
        have hqloop := OddWeird470C363.qLoopL_sound
          (fun u s qlo => if OddWeird470C363.okL u then OddWeird470C363.lchk1 u s qlo else true)
          (fun u s qlo => (if OddWeird470C363.okL u then OddWeird470C363.lchk1 u s qlo else true) = true)
          (fun _ _ _ h => h) (fun _ _ _ h => by simp [h])
          15 1 u1 s1 (q1 + 2) q2 a2 hlchk2_if.2 (le_trans hq1_55 (Nat.le_add_right q1 2)) hq2_le
          (by rw [Nat.odd_iff.1 hq2_odd, Nat.add_mod_right q1 2, Nat.odd_iff.1 hq1_odd]) hq2_pr ha2 hu1_q2_2 hokrem2 hu1_a2_q21
        simpa [u2, hs2_eq] using hqloop
      · simp only [OddWeird470C363.okL, decide_eq_true_eq, not_lt] at hok1
        have hok2_f : OddWeird470C363.okL u2 = false := by
          simp only [OddWeird470C363.okL, decide_eq_false_iff_not, not_lt]
          have : u1 ≤ u2 := Nat.le_mul_of_pos_right u1 (pow_pos hq2_pr.pos a2)
          exact le_trans hok1 (Nat.mul_le_mul this this)
        simp [hok2_f]
    have hnoFail2 : u2 + 54 * q3 + 51 ≤ s2 := by
      by_cases hok2 : OddWeird470C363.okL u2 = true
      · simp only [hok2, ↓reduceIte, OddWeird470C363.lchk1, hdef2, ↓reduceIte] at hlchk1_if
        have hrem1 : OddWeird470C363.okRem u2 s2 q3 1 = true := by
          simp only [OddWeird470C363.okRem, OddWeird470C363.remDen, OddWeird470C363.remNum, mul_one, decide_eq_true_eq]
          have hmul_sig : (q3 - 1) * OddWeird470C363.sigmaPE q3 a3 < q3 * q3 ^ a3 := by
            have hsig := OddWeird470C363.mul_sub_sigmaPE q3 a3 (Nat.one_le_of_lt hq3_2)
            rw [pow_succ'] at hsig; exact Nat.lt_of_succ_le (le_of_eq hsig)
          have hmul : (2 * u2 * (q3 - 1)) * q3 ^ a3 < (s2 * q3) * q3 ^ a3 := by
            calc (2 * u2 * (q3 - 1)) * q3 ^ a3 = 2 * (u2 * q3 ^ a3) * (q3 - 1) := by ring
              _ < OddWeird470C363.sumDivs n * (q3 - 1) :=
                Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq]; exact hab_n) (Nat.sub_pos_of_lt (lt_trans (by decide : 1 < 2) hq3_2))
              _ = s2 * ((q3 - 1) * OddWeird470C363.sigmaPE q3 a3) := by rw [hsn_eq]; ring
              _ < s2 * (q3 * q3 ^ a3) := by
                have hs2_pos : 0 < s2 := by
                  refine Nat.pos_of_ne_zero (fun hs0 => ?_)
                  have hn_sum_pos : 0 < OddWeird470C363.sumDivs n := lt_of_le_of_lt (Nat.zero_le _) hab_n
                  rw [hsn_eq, hs0, zero_mul] at hn_sum_pos; exact Nat.lt_irrefl 0 hn_sum_pos
                exact Nat.mul_lt_mul_of_pos_left hmul_sig hs2_pos
              _ = (s2 * q3) * q3 ^ a3 := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        exact OddWeird470C363.nodeOK_sound hlchk1_if hq3_le (le_trans (by decide : 2 ≤ 55) hq3_55) (Nat.le_add_left 2 q2) (by simpa only [pow_one] using hu2_q3) hrem1
      · simp only [OddWeird470C363.okL, decide_eq_true_eq, not_lt] at hok2
        exact OddWeird470C363.deep_noFail hq3_55 hinv2 hu2_q3 hok2
    have hbig2 : 54 * q3 + 51 ≤ OddWeird470C363.sumProp u2 := by
      have : (54 * q3 + 51) + u2 ≤ OddWeird470C363.sumProp u2 + u2 := by
        rw [← OddWeird470C363.sumDivs_eq_sumProp_add u2]
        calc (54 * q3 + 51) + u2 = u2 + 54 * q3 + 51 := by ring
          _ ≤ s2 := hnoFail2
      exact Nat.le_of_add_le_add_right this
    have hcovn : OddWeird470C363.Cov n := by
      rw [hn_eq]; exact OddWeird470C363.cov_qlift hq3_pr (le_trans (by decide : 37 ≤ 55) hq3_55) hq3_nd h3_2 hu2_pos hcov2 hbig2 a3
    have hu0_51 : 51 ≤ u0 := by
      have hp5 : 25 ≤ 5 ^ e5 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he5)
      have h35 : 51 ≤ 3 * 5 ^ e5 := by omega
      dsimp only [u0]
      exact le_trans h35 (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e13))
        (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e23))
          (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e37))))
    have hu0_le_n : u0 ≤ n := by
      rw [hn_eq]; dsimp [u2, u1]
      exact le_trans (Nat.le_mul_of_pos_right u0 (pow_pos hq1_pr.pos a1))
        (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq2_pr.pos a2))
          (Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3)))
    exact OddWeird470C363.not_weird_of_cov (le_trans hu0_51 hu0_le_n) hcovn hw h51
  · have hD_lt51 : D < 51 := lt_of_not_ge h51
    have hD_pos : 0 < D := Nat.sub_pos_of_lt hw.1
    have hD_cases : D = 2 ∨ D = 7 ∨ D = 10 ∨ D = 11 ∨ D = 12 ∨ D = 35 := by
      by_contra hnot
      have hne2 : D ≠ 2 := fun h => hnot (Or.inl h)
      have hne7 : D ≠ 7 := fun h => hnot (Or.inr (Or.inl h))
      have hne10 : D ≠ 10 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hne11 : D ≠ 11 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hne12 : D ≠ 12 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have hne35 : D ≠ 35 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      obtain ⟨T, hTsub, hTsum⟩ := OddWeird470C363.small_cov_829725 hD_pos hD_lt51 hne2 hne7 hne10 hne11 hne12 hne35
      have h829725_dvd : 829725 ∣ n := by
        have he5_eq : e5 = 2 + (e5 - 2) := by omega
        have he13_eq : e13 = 1 + (e13 - 1) := by omega
        have he23_eq : e23 = 1 + (e23 - 1) := by omega
        have he37_eq : e37 = 1 + (e37 - 1) := by omega
        have : 829725 ∣ u0 := by
          dsimp [u0]; rw [he5_eq, he13_eq, he23_eq, he37_eq, pow_add, pow_add, pow_add, pow_add]
          exact ⟨5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) * 37 ^ (e37 - 1), by ring⟩
        exact dvd_trans this (by rw [hn_eq]; dsimp [u2, u1]; exact ⟨q1 ^ a1 * q2 ^ a2 * q3 ^ a3, by ring⟩)
      have hTsub_n : T ⊆ n.properDivisors := Finset.Subset.trans hTsub (OddWeird470C363.propDiv_subset_of_dvd hn_pos h829725_dvd)
      exact hw.2 (OddWeird470C363.pseudoperfect_of_sumProp hn_pos hw.1 T hTsub_n hTsum)
    have hu0_308 : u0.Coprime 308 := by
      have hc3 : (3 : ℕ).Coprime 308 := by decide
      have hc5 : (5 ^ e5).Coprime 308 := Nat.Coprime.pow_left e5 (by decide)
      have hc13 : (13 ^ e13).Coprime 308 := Nat.Coprime.pow_left e13 (by decide)
      have hc23 : (23 ^ e23).Coprime 308 := Nat.Coprime.pow_left e23 (by decide)
      have hc37 : (37 ^ e37).Coprime 308 := Nat.Coprime.pow_left e37 (by decide)
      exact (((hc3.mul_left hc5).mul_left hc13).mul_left hc23).mul_left hc37
    have hcop_q_308 : ∀ {q : ℕ}, q.Prime → 55 ≤ q → q.Coprime 308 := by
      intro q hq h55
      have hq2 : q.Coprime 2 := (Nat.coprime_primes hq (by decide : Nat.Prime 2)).2 (lt_of_lt_of_le (by decide : 2 < 55) h55).ne'
      have hq7 : q.Coprime 7 := (Nat.coprime_primes hq (by decide : Nat.Prime 7)).2 (lt_of_lt_of_le (by decide : 7 < 55) h55).ne'
      have hq11 : q.Coprime 11 := (Nat.coprime_primes hq (by decide : Nat.Prime 11)).2 (lt_of_lt_of_le (by decide : 11 < 55) h55).ne'
      exact ((hq2.mul_right hq2).mul_right hq7).mul_right hq11
    have hu1_308 : u1.Coprime 308 := hu0_308.mul_left (Nat.Coprime.pow_left a1 (hcop_q_308 hq1_pr hq1_55))
    have hu2_308 : u2.Coprime 308 := hu1_308.mul_left (Nat.Coprime.pow_left a2 (hcop_q_308 hq2_pr hq2_55))
    have hcop_u0_tail : u0.Coprime (q1 ^ a1 * q2 ^ a2 * q3 ^ a3) := by
      have c1 : u0.Coprime (q1 ^ a1) := (hq1_pr.coprime_iff_not_dvd.2 hq1_nd).symm.pow_right a1
      have c2 : u0.Coprime (q2 ^ a2) := (hq2_pr.coprime_iff_not_dvd.2 (fun h => hcop_q hq2_pr hq2_55 h)).symm.pow_right a2
      have c3 : u0.Coprime (q3 ^ a3) := (hq3_pr.coprime_iff_not_dvd.2 (fun h => hcop_q hq3_pr hq3_55 h)).symm.pow_right a3
      exact (c1.mul_right c2).mul_right c3
    have hcop_u1_tail : u1.Coprime (q2 ^ a2 * q3 ^ a3) := by
      have c2 : u1.Coprime (q2 ^ a2) := (hq2_pr.coprime_iff_not_dvd.2 hq2_nd).symm.pow_right a2
      have c3 : u1.Coprime (q3 ^ a3) := (hq3_pr.coprime_iff_not_dvd.2 (fun h => hq3_nd (dvd_mul_of_dvd_left h _))).symm.pow_right a3
      exact c2.mul_right c3
    have hcop_u2_tail : u2.Coprime (q3 ^ a3) := (hq3_pr.coprime_iff_not_dvd.2 hq3_nd).symm.pow_right a3
    have hok0 : OddWeird470C363.okB u0 s0 = true :=
      OddWeird470C363.okB_of_prefix (by rw [hn_eq]; dsimp [u2, u1]; ring) hcop_u0_tail hu0_308 rfl hdef0 hD_eq hD_cases
    have hchk2 : OddWeird470C363.chk2 u1 s1 (q1 + 2) = true := by
      simp only [OddWeird470C363.chk3, hok0, ↓reduceIte] at hchk3
      have := OddWeird470C363.qLoop_sound OddWeird470C363.chk2
        (fun u s qlo => OddWeird470C363.chk2 u s qlo = true) (fun _ _ _ h => h)
        10 2 u0 s0 55 q1 a1 hchk3 le_rfl hq1_55
        (by rw [Nat.odd_iff.1 hq1_odd]) hq1_pr ha1 hu0_q1_3 hokrem3 hu0_a1_q12
      simpa [u1, hs1_eq] using this
    have hok1 : OddWeird470C363.okB u1 s1 = true :=
      OddWeird470C363.okB_of_prefix (by rw [hn_eq]; dsimp [u2]; ring) hcop_u1_tail hu1_308 rfl hdef1 hD_eq hD_cases
    have hchk1 : OddWeird470C363.chk1 u2 s2 (q2 + 2) = true := by
      simp only [OddWeird470C363.chk2, hok1, ↓reduceIte] at hchk2
      have := OddWeird470C363.qLoop_sound OddWeird470C363.chk1
        (fun u s qlo => OddWeird470C363.chk1 u s qlo = true) (fun _ _ _ h => h)
        15 1 u1 s1 (q1 + 2) q2 a2 hchk2 (le_trans hq1_55 (Nat.le_add_right q1 2)) hq2_le
        (by rw [Nat.odd_iff.1 hq2_odd, Nat.add_mod_right q1 2, Nat.odd_iff.1 hq1_odd]) hq2_pr ha2 hu1_q2_2 hokrem2 hu1_a2_q21
      simpa [u2, hs2_eq] using this
    have hok2 : OddWeird470C363.okB u2 s2 = true :=
      OddWeird470C363.okB_of_prefix hn_eq hcop_u2_tail hu2_308 rfl hdef2 hD_eq hD_cases
    simp only [OddWeird470C363.chk1, hok2, ↓reduceIte] at hchk1
    have hs2_51 : 51 ≤ s2 := by
      have hu2_100 : 100 ≤ u2 := by
        have hp5 : 25 ≤ 5 ^ e5 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he5)
        have h35 : 75 ≤ 3 * 5 ^ e5 := by omega
        have h35_13 : 100 ≤ 3 * 5 ^ e5 * 13 ^ e13 := by
          have hp13 : 13 ≤ 13 ^ e13 := Nat.le_self_pow (by omega) 13
          calc 100 ≤ 75 * 13 := by decide
            _ ≤ 3 * 5 ^ e5 * 13 ^ e13 := Nat.mul_le_mul h35 hp13
        dsimp only [u2, u1, u0]
        exact le_trans h35_13 (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e23))
          (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e37))
            (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq1_pr.pos a1))
              (Nat.le_mul_of_pos_right _ (pow_pos hq2_pr.pos a2)))))
      have := hinv2
      omega
    have hnb_n : u2 * q3 ^ a3 < OddWeird470C363.NB := by rw [← hn_eq]; exact hn_lt_NB
    have hab_n2 : 2 * u2 * q3 ^ a3 < s2 * OddWeird470C363.sigmaPE q3 a3 := by rw [mul_assoc, ← hn_eq, ← hsn_eq]; exact hab_n
    have hDeq2 : s2 * OddWeird470C363.sigmaPE q3 a3 - 2 * u2 * q3 ^ a3 = D := by
      have hlin : 2 * u2 * q3 ^ a3 = 2 * (u2 * q3 ^ a3) := mul_assoc 2 u2 (q3 ^ a3)
      rw [← hsn_eq, hD_eq, hn_eq, hlin, Nat.add_sub_cancel_left]
    have hle50 : s2 * OddWeird470C363.sigmaPE q3 a3 - 2 * u2 * q3 ^ a3 ≤ 50 := by rw [hDeq2]; exact Nat.le_of_lt_succ hD_lt51
    have hqb := OddWeird470C363.last_q_bounds hs2_51 hdef2 (le_trans (by decide : 2 ≤ 55) hq3_55) ha3 hab_n2 hle50
    have hstart := OddWeird470C363.chk1Start_le hq3_le hdef2 hq3_odd hqb.1
    have hhi := OddWeird470C363.le_chk1Hi hu2_pos hdef2 hu2_q3 hqb.2
    have hbad := OddWeird470C363.lastQ_sound 20 u2 s2 (OddWeird470C363.chk1Start u2 s2 (q2 + 2))
      (OddWeird470C363.chk1Hi u2 s2) q3 hchk1 hstart.1 hhi hstart.2 hq3_pr hq3_55 a3 ha3 hnb_n hab_n2
    rw [hDeq2] at hbad
    rcases hD_cases with h2 | h7 | h10 | h11 | h12 | h35
    · exact hbad.1 h2
    · exact hbad.2.1 h7
    · exact hbad.2.2.1 h10
    · exact hbad.2.2.2.1 h11
    · exact hbad.2.2.2.2.1 h12
    · exact hbad.2.2.2.2.2 h35
