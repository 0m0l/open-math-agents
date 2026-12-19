import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @dr-jun

namespace OddWeird470H4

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
  ∀ t : ℕ, 18 ≤ t → t + 18 ≤ sumProp N → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

theorem pseudoperfect_of_sumProp {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors) (hsum : ∑ d ∈ T, d = sumProp n - n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hlt : n < sumProp n := hab
  have h1 : (∑ d ∈ n.properDivisors \ T, d) + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  change (∑ d ∈ n.properDivisors \ T, d) + (∑ d ∈ T, d) = sumProp n at h1
  omega

theorem not_weird_of_cov {n : ℕ} (h18 : 18 ≤ n) (hcov : Cov n) (hw : n.Weird)
    (hge : 18 ≤ sumProp n - n) : False := by
  have hn : 0 < n := by omega
  have hab : n.Abundant := hw.1
  have hnp : ¬ n.Pseudoperfect := hw.2
  have hlt : n < sumProp n := hab
  have hbound : (sumProp n - n) + 18 ≤ sumProp n := by omega
  obtain ⟨T, hT, hsum⟩ := hcov (sumProp n - n) hge hbound
  exact hnp (pseudoperfect_of_sumProp hn hab T hT hsum)

theorem lift_mid {M p W : ℕ} (R0 : Finset ℕ) (hp : 2 ≤ p) (hcovM : Cov M)
    (hR0_sub : R0 ⊆ (M * p).properDivisors) (hR0_ndvd : ∀ r ∈ R0, ¬ p ∣ r)
    (hres : ∀ rem : ℕ, rem < p → ∃ R ⊆ R0, (∑ d ∈ R, d) % p = rem ∧ ∑ d ∈ R, d ≤ W)
    {t : ℕ} (ht_lo : 18 * p + W ≤ t) (ht_hi : t ≤ p * (sumProp M - 18)) :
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
  have h18p : 18 * p ≤ p * q := by omega
  have h18q : 18 ≤ q := by nlinarith
  have hsub18 : 18 ≤ sumProp M - 18 := by nlinarith
  have hq_hi : p * q ≤ p * (sumProp M - 18) := by omega
  have hq_le : q ≤ sumProp M - 18 := by nlinarith
  have hq_bound : q + 18 ≤ sumProp M := by omega
  obtain ⟨T0, hT0sub, hT0sum⟩ := hcovM q h18q hq_bound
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
    (hlow : ∀ t : ℕ, 18 ≤ t → t ≤ 18 * p + W → ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t)
    (_h36 : 36 ≤ sumProp M)
    (hcond : sumDivs M + 36 * p ≤ p * sumProp M) :
    Cov (M * p) := by
  have hp2 : 2 ≤ p := hp.two_le
  have htop : sumProp (M * p) ≤ 2 * p * (sumProp M - 18) := by
    have hmul := sumProp_mul_prime_le hM hp
    have hsub : p * (sumProp M - 18) + 18 * p = p * sumProp M := by
      rw [Nat.mul_sub_left_distrib]
      have h18p : 18 * p ≤ p * sumProp M := by nlinarith
      omega
    nlinarith
  have hmid : ∀ x : ℕ, 18 ≤ x → x ≤ p * (sumProp M - 18) →
      ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = x := by
    intro x hx18 hxhi
    by_cases hxlo : x ≤ 18 * p + W
    · exact hlow x hx18 hxlo
    · exact lift_mid R0 hp2 hcovM hR0_sub hR0_ndvd hres (by omega) hxhi
  intro t ht18 hthi
  by_cases htle : t ≤ p * (sumProp M - 18)
  · exact hmid t ht18 htle
  · set t' := sumProp (M * p) - t
    have hmul2 : 2 * p * (sumProp M - 18) = p * (sumProp M - 18) + p * (sumProp M - 18) := by ring
    have ht'18 : 18 ≤ t' := by omega
    have ht'hi : t' ≤ p * (sumProp M - 18) := by omega
    obtain ⟨U, hUsub, hUsum⟩ := hmid t' ht'18 ht'hi
    refine ⟨(M * p).properDivisors \ U, Finset.sdiff_subset, ?_⟩
    have hsum := Finset.sum_sdiff (f := fun x => x) hUsub
    change (∑ d ∈ (M * p).properDivisors \ U, d) + ∑ d ∈ U, d = sumProp (M * p) at hsum
    omega

theorem cov_lift_auto {M p W : ℕ} (R0 : Finset ℕ) (hM : 0 < M) (hp : p.Prime)
    (hcovM : Cov M) (hR0_sub : R0 ⊆ (M * p).properDivisors)
    (hR0_ndvd : ∀ r ∈ R0, ¬ p ∣ r)
    (hres : ∀ rem : ℕ, rem < p → ∃ R ⊆ R0, (∑ d ∈ R, d) % p = rem ∧ ∑ d ∈ R, d ≤ W)
    (hlow_bound : 18 * p + W + 18 ≤ sumProp M)
    (hcond : sumDivs M + 36 * p ≤ p * sumProp M) :
    Cov (M * p) := by
  have h36 : 36 ≤ sumProp M := by
    have := hp.two_le
    omega
  have hlow : ∀ t : ℕ, 18 ≤ t → t ≤ 18 * p + W →
      ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t := by
    intro t ht18 hthi
    have hMpos : 0 < M * p := Nat.mul_pos hM hp.pos
    have hsub : M.properDivisors ⊆ (M * p).properDivisors :=
      propDiv_subset_of_dvd hMpos (dvd_mul_right M p)
    obtain ⟨T, hT, hsum⟩ := hcovM t ht18 (by omega)
    exact ⟨T, Finset.Subset.trans hT hsub, hsum⟩
  exact cov_lift R0 hM hp hcovM hR0_sub hR0_ndvd hres hlow h36 hcond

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

def baseL : List ℕ := [175, 105, 75, 35, 25, 21, 15, 7, 5, 3, 1]
def smallL : List ℕ := [15, 7, 5, 3, 1]

theorem baseL_nodup : baseL.Nodup := by decide
theorem smallL_nodup : smallL.Nodup := by decide
theorem baseL_prop_bool : baseL.all (fun d => d < 525 && 525 % d == 0) = true := by decide
theorem smallL_prop_bool : smallL.all (fun d => d < 525 && 525 % d == 0) = true := by decide

theorem baseL_prop : ∀ d ∈ baseL, d ∈ (525 : ℕ).properDivisors := by
  intro d hd
  have hb := List.all_eq_true.1 baseL_prop_bool d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact mem_properDivisors_iff_mod.2 hb

theorem smallL_prop : ∀ d ∈ smallL, d ∈ (525 : ℕ).properDivisors := by
  intro d hd
  have hb := List.all_eq_true.1 smallL_prop_bool d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact mem_properDivisors_iff_mod.2 hb

theorem sumDivs_21 : sumDivs 21 = 32 := by decide

theorem sumDivs_525 : sumDivs 525 = 992 := by
  have h525 : (525 : ℕ) = 21 * 5 ^ 2 := by decide
  rw [h525, sumDivs_mul_prime_pow (by decide : Nat.Prime 5) (by decide)]
  rw [sumDivs_21]
  decide

theorem sumProp_525 : sumProp 525 = 467 := by
  have := sumDivs_eq_sumProp_add 525
  rw [sumDivs_525] at this
  omega

theorem baseL_cov_bool : allBits (maskOf baseL) 10 18 432 = true := by decide
theorem smallL_cov_bool :
    ([1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] : List ℕ).all
      (fun t => (maskOf smallL).testBit t) = true := by decide

theorem cov_525 : Cov 525 := by
  intro t ht18 hthi
  rw [sumProp_525] at hthi
  have hbit : (maskOf baseL).testBit t = true :=
    allBits_sound 10 baseL_cov_bool ht18 (by omega) (by decide)
  obtain ⟨S, hsub, hsum⟩ := maskOf_sound baseL t hbit
  obtain ⟨T, hTsub, hTsum⟩ := subset_of_sublist baseL_nodup baseL_prop hsub
  exact ⟨T, hTsub, hTsum.trans hsum⟩

theorem small_cov_525 {D : ℕ} (h0 : 0 < D) (h18 : D < 18)
    (hne2 : D ≠ 2) (hne14 : D ≠ 14) (hne17 : D ≠ 17) :
    ∃ T ⊆ (525 : ℕ).properDivisors, ∑ d ∈ T, d = D := by
  have hmem : D ∈ ([1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hall := List.all_eq_true.1 smallL_cov_bool D hmem
  obtain ⟨S, hsub, hsum⟩ := maskOf_sound smallL D hall
  obtain ⟨T, hTsub, hTsum⟩ := subset_of_sublist smallL_nodup smallL_prop hsub
  exact ⟨T, hTsub, hTsum.trans hsum⟩

def R5 : Finset ℕ := {1, 3, 7}

theorem R5_res : ∀ rem : ℕ, rem < 5 → ∃ R ⊆ R5, (∑ d ∈ R, d) % 5 = rem ∧ ∑ d ∈ R, d ≤ 7 := by
  intro rem hrem
  have h01234 : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
  rcases h01234 with rfl | rfl | rfl | rfl | rfl
  · refine ⟨∅, Finset.empty_subset _, by decide, by decide⟩
  · refine ⟨{1}, ?_, by decide, by decide⟩; decide
  · refine ⟨{7}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3}, ?_, by decide, by decide⟩; decide

theorem R5_ndvd : ∀ r ∈ R5, ¬ 5 ∣ r := by decide

theorem cov_525_pow5 (k : ℕ) : Cov (525 * 5 ^ k) := by
  induction k with
  | zero => simpa using cov_525
  | succ k ih =>
    have hM : 0 < 525 * 5 ^ k := Nat.mul_pos (by decide) (pow_pos (by decide) k)
    have h3M : 3 ∣ 525 * 5 ^ k := dvd_mul_of_dvd_left (by decide) _
    have h3lt : 3 < 525 * 5 ^ k := by
      have hp1 : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide)
      omega
    have h525_dvd : 525 ∣ 525 * 5 ^ k * 5 := dvd_mul_of_dvd_left (dvd_mul_right 525 (5 ^ k)) 5
    have hR0_sub : R5 ⊆ (525 * 5 ^ k * 5).properDivisors := by
      intro r hr
      have hr525 : r ∈ (525 : ℕ).properDivisors := by revert r hr; decide
      exact propDiv_subset_of_dvd (Nat.mul_pos hM (by decide)) h525_dvd hr525
    have hsp : 467 ≤ sumProp (525 * 5 ^ k) := by
      calc 467 = sumProp 525 := sumProp_525.symm
        _ ≤ sumProp (525 * 5 ^ k) := sumProp_le_of_dvd hM (dvd_mul_right 525 (5 ^ k))
    have hcond : sumDivs (525 * 5 ^ k) + 36 * 5 ≤ 5 * sumProp (525 * 5 ^ k) := by
      have h4 := sumDivs_le_four_sumProp h3M h3lt
      omega
    have hstep := cov_lift_auto R5 hM (by decide : Nat.Prime 5) ih hR0_sub R5_ndvd R5_res
      (by omega) hcond
    simpa [pow_succ, mul_assoc] using hstep

theorem cov_21_pow5 {e2 : ℕ} (he2 : 2 ≤ e2) : Cov (21 * 5 ^ e2) := by
  have hp5 : 5 ^ e2 = 5 ^ 2 * 5 ^ (e2 - 2) := by
    rw [← pow_add, show 2 + (e2 - 2) = e2 by omega]
  have heq : 21 * 5 ^ e2 = 525 * 5 ^ (e2 - 2) := by
    rw [hp5]
    ring
  rw [heq]
  exact cov_525_pow5 (e2 - 2)

theorem cov_525_61 : Cov (525 * 61) := by
  have h525_sub : (525 : ℕ).properDivisors ⊆ (525 * 61).properDivisors :=
    propDiv_subset_of_dvd (by decide) (dvd_mul_right 525 61)
  have hmem_183 : 183 ∈ (525 * 61).properDivisors := mem_properDivisors_iff_mod.2 (by decide)
  have hmem_525 : 525 ∈ (525 * 61).properDivisors := mem_properDivisors_iff_mod.2 (by decide)
  have hmem_915 : 915 ∈ (525 * 61).properDivisors := mem_properDivisors_iff_mod.2 (by decide)
  have hnd_183 : 183 ∉ (525 : ℕ).properDivisors := by
    rw [mem_properDivisors_iff_mod]; decide
  have hnd_525 : 525 ∉ (525 : ℕ).properDivisors := by
    rw [mem_properDivisors_iff_mod]; decide
  have hnd_915 : 915 ∉ (525 : ℕ).properDivisors := by
    rw [mem_properDivisors_iff_mod]; decide
  have hndvd61 : ∀ r ∈ (525 : ℕ).properDivisors, ¬ 61 ∣ r := by
    intro r hr h61
    have hr525 := (Nat.mem_properDivisors.1 hr).1
    exact absurd (dvd_trans h61 hr525) (by decide)
  have hres61 : ∀ rem : ℕ, rem < 61 →
      ∃ R ⊆ (525 : ℕ).properDivisors, (∑ d ∈ R, d) % 61 = rem ∧ ∑ d ∈ R, d ≤ 121 := by
    intro rem hrem
    by_cases h0 : rem = 0
    · subst h0; exact ⟨∅, Finset.empty_subset _, by decide, by decide⟩
    · have ht18 : 18 ≤ rem + 61 := by omega
      have hthi : rem + 61 + 18 ≤ sumProp 525 := by rw [sumProp_525]; omega
      obtain ⟨R, hRsub, hRsum⟩ := cov_525 (rem + 61) ht18 hthi
      refine ⟨R, hRsub, ?_, ?_⟩
      · rw [hRsum]; omega
      · rw [hRsum]; omega
  have hlow61 : ∀ t : ℕ, 18 ≤ t → t ≤ 18 * 61 + 121 →
      ∃ T ⊆ (525 * 61).properDivisors, ∑ d ∈ T, d = t := by
    intro t ht18 hthi
    by_cases h1 : t ≤ 449
    · obtain ⟨T, hT, hsum⟩ := cov_525 t ht18 (by rw [sumProp_525]; omega)
      exact ⟨T, Finset.Subset.trans hT h525_sub, hsum⟩
    · by_cases h2 : t ≤ 632
      · obtain ⟨T, hT, hsum⟩ := cov_525 (t - 183) (by omega) (by rw [sumProp_525]; omega)
        have hnot : 183 ∉ T := fun hm => hnd_183 (hT hm)
        refine ⟨insert 183 T, Finset.insert_subset hmem_183 (Finset.Subset.trans hT h525_sub), ?_⟩
        rw [Finset.sum_insert hnot, hsum]; omega
      · by_cases h3 : t ≤ 974
        · obtain ⟨T, hT, hsum⟩ := cov_525 (t - 525) (by omega) (by rw [sumProp_525]; omega)
          have hnot : 525 ∉ T := fun hm => hnd_525 (hT hm)
          refine ⟨insert 525 T, Finset.insert_subset hmem_525 (Finset.Subset.trans hT h525_sub), ?_⟩
          rw [Finset.sum_insert hnot, hsum]; omega
        · obtain ⟨T, hT, hsum⟩ := cov_525 (t - 915) (by omega) (by rw [sumProp_525]; omega)
          have hnot : 915 ∉ T := fun hm => hnd_915 (hT hm)
          refine ⟨insert 915 T, Finset.insert_subset hmem_915 (Finset.Subset.trans hT h525_sub), ?_⟩
          rw [Finset.sum_insert hnot, hsum]; omega
  have h36 : 36 ≤ sumProp 525 := by rw [sumProp_525]; omega
  have hcond : sumDivs 525 + 36 * 61 ≤ 61 * sumProp 525 := by
    rw [sumDivs_525, sumProp_525]; omega
  exact cov_lift (525 : ℕ).properDivisors (by decide) (by decide : Nat.Prime 61) cov_525
    h525_sub hndvd61 hres61 hlow61 h36 hcond

theorem cov_qlift {M q : ℕ} (hq : q.Prime) (hq18 : 18 ≤ q) (hqM : ¬ q ∣ M)
    (h3M : 3 ∣ M) (hMpos : 0 < M) (hcovM : Cov M) (hbig : 21 * q + 18 ≤ sumProp M) :
    ∀ e : ℕ, Cov (M * q ^ e) := by
  have hR0_ndvd : ∀ r ∈ M.properDivisors, ¬ q ∣ r := by
    intro r hr hqr
    exact hqM (dvd_trans hqr (Nat.mem_properDivisors.1 hr).1)
  have hres : ∀ rem : ℕ, rem < q →
      ∃ R ⊆ M.properDivisors, (∑ d ∈ R, d) % q = rem ∧ ∑ d ∈ R, d ≤ 2 * q := by
    intro rem hrem
    by_cases h0 : rem = 0
    · subst h0; exact ⟨∅, Finset.empty_subset _, by rw [Finset.sum_empty]; simp, by rw [Finset.sum_empty]; omega⟩
    · obtain ⟨R, hRsub, hRsum⟩ := hcovM (rem + q) (by omega) (by omega)
      refine ⟨R, hRsub, ?_, ?_⟩
      · rw [hRsum, Nat.add_mod_right, Nat.mod_eq_of_lt hrem]
      · rw [hRsum]; omega
  intro e
  induction e with
  | zero => simpa using hcovM
  | succ k ih =>
    have hMkpos : 0 < M * q ^ k := Nat.mul_pos hMpos (pow_pos hq.pos k)
    have hMkdvd : M ∣ M * q ^ k * q := dvd_mul_of_dvd_left (dvd_mul_right M (q ^ k)) q
    have hR0_sub : M.properDivisors ⊆ (M * q ^ k * q).properDivisors :=
      propDiv_subset_of_dvd (Nat.mul_pos hMkpos hq.pos) hMkdvd
    have hsp : 21 * q + 18 ≤ sumProp (M * q ^ k) :=
      le_trans hbig (sumProp_le_of_dvd hMkpos (dvd_mul_right M (q ^ k)))
    have hlow : 18 * q + 2 * q + 18 ≤ sumProp (M * q ^ k) := by omega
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
    have hcond : sumDivs (M * q ^ k) + 36 * q ≤ q * sumProp (M * q ^ k) := by
      have h4 := sumDivs_le_four_sumProp h3Mk h3lt
      have h18q : 18 * q ≤ sumProp (M * q ^ k) := by omega
      have h36q : 36 * q ≤ 2 * sumProp (M * q ^ k) := by omega
      have h6q : 6 * sumProp (M * q ^ k) ≤ q * sumProp (M * q ^ k) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hstep := cov_lift_auto M.properDivisors hMkpos hq ih hR0_sub hR0_ndvd hres hlow hcond
    simpa [pow_succ, mul_assoc] using hstep

theorem sumProp_525_61 : sumProp (525 * 61) = 29479 := by
  have hsd : sumDivs (525 * 61) = 61504 := by
    rw [show (525 * 61 : ℕ) = 525 * 61 ^ 1 by decide,
        sumDivs_mul_prime_pow (by decide : Nat.Prime 61) (by decide), sumDivs_525]
    decide
  have := sumDivs_eq_sumProp_add (525 * 61)
  rw [hsd] at this
  omega

theorem sumProp_2625 : sumProp 2625 = 2367 := by
  have h2625 : (2625 : ℕ) = 21 * 5 ^ 3 := by decide
  have hsd : sumDivs 2625 = 4992 := by
    rw [h2625, sumDivs_mul_prime_pow (by decide : Nat.Prime 5) (by decide), sumDivs_21]
    decide
  have := sumDivs_eq_sumProp_add 2625
  rw [hsd] at this
  omega

theorem cov_slot_prefix {e2 e3 e4 : ℕ} (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (_he4 : 1 ≤ e4) :
    Cov (21 * 5 ^ e2 * 61 ^ e3 * 67 ^ e4) := by
  have h61 : Cov (21 * 5 ^ e2 * 61 ^ e3) := by
    rcases eq_or_lt_of_le he2 with rfl | he2gt
    · have h52561 : ∀ k : ℕ, Cov (525 * 61 * 61 ^ k) := by
        have hM : 0 < 525 * 61 := by decide
        have h3M : 3 ∣ 525 * 61 := by decide
        have hnd : ¬ 61 ∣ 525 := by decide
        have hbig : 21 * 61 + 18 ≤ sumProp (525 * 61) := by rw [sumProp_525_61]; omega
        -- For 525 * 61 * 61^k, R0 is 525.properDivisors (coprime to 61)
        intro k
        induction k with
        | zero => simpa using cov_525_61
        | succ k' ih =>
          have hMkpos : 0 < 525 * 61 * 61 ^ k' := Nat.mul_pos hM (pow_pos (by decide) k')
          have hMkdvd : 525 ∣ 525 * 61 * 61 ^ k' * 61 :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 525 61) _) 61
          have hR0_sub : (525 : ℕ).properDivisors ⊆ (525 * 61 * 61 ^ k' * 61).properDivisors :=
            propDiv_subset_of_dvd (Nat.mul_pos hMkpos (by decide)) hMkdvd
          have hndvd61 : ∀ r ∈ (525 : ℕ).properDivisors, ¬ 61 ∣ r := by
            intro r hr h61
            have hr525 := (Nat.mem_properDivisors.1 hr).1
            exact absurd (dvd_trans h61 hr525) (by decide)
          have hres61 : ∀ rem : ℕ, rem < 61 →
              ∃ R ⊆ (525 : ℕ).properDivisors, (∑ d ∈ R, d) % 61 = rem ∧ ∑ d ∈ R, d ≤ 121 := by
            intro rem hrem
            by_cases h0 : rem = 0
            · subst h0; exact ⟨∅, Finset.empty_subset _, by rw [Finset.sum_empty]; simp, by rw [Finset.sum_empty]; omega⟩
            · obtain ⟨R, hRsub, hRsum⟩ := cov_525 (rem + 61) (by omega) (by rw [sumProp_525]; omega)
              refine ⟨R, hRsub, ?_, ?_⟩
              · rw [hRsum, Nat.add_mod_right, Nat.mod_eq_of_lt hrem]
              · rw [hRsum]; omega
          have hsp : 29479 ≤ sumProp (525 * 61 * 61 ^ k') := by
            calc 29479 = sumProp (525 * 61) := sumProp_525_61.symm
              _ ≤ sumProp (525 * 61 * 61 ^ k') :=
                sumProp_le_of_dvd hMkpos (dvd_mul_right (525 * 61) (61 ^ k'))
          have h3Mk : 3 ∣ 525 * 61 * 61 ^ k' :=
            dvd_mul_of_dvd_left h3M _
          have h3lt : 3 < 525 * 61 * 61 ^ k' := by
            have hp1 : 1 ≤ 61 ^ k' := Nat.one_le_pow k' 61 (by decide)
            omega
          have hcond : sumDivs (525 * 61 * 61 ^ k') + 36 * 61 ≤ 61 * sumProp (525 * 61 * 61 ^ k') := by
            have h4 := sumDivs_le_four_sumProp h3Mk h3lt
            omega
          have hstep := cov_lift_auto (525 : ℕ).properDivisors hMkpos (by decide : Nat.Prime 61)
            ih hR0_sub hndvd61 hres61 (by omega) hcond
          simpa [pow_succ, mul_assoc] using hstep
      have hp61 : 61 ^ e3 = 61 * 61 ^ (e3 - 1) := by
        rw [← pow_succ', show e3 - 1 + 1 = e3 by omega]
      have hmul_eq : 21 * 5 ^ 2 * 61 ^ e3 = 525 * 61 * 61 ^ (e3 - 1) := by
        rw [hp61]
        ring
      rw [hmul_eq]
      exact h52561 (e3 - 1)
    · have hMpos : 0 < 21 * 5 ^ e2 := Nat.mul_pos (by decide) (pow_pos (by decide) e2)
      have h3M : 3 ∣ 21 * 5 ^ e2 := dvd_mul_of_dvd_left (by decide) _
      have hnd : ¬ 61 ∣ 21 * 5 ^ e2 := by
        intro hdvd
        have hq : (61 : ℕ).Prime := by decide
        rcases hq.dvd_mul.1 hdvd with h21 | h5
        · exact absurd h21 (by decide)
        · exact absurd (hq.dvd_of_dvd_pow h5) (by decide)
      have hdvd2625 : 2625 ∣ 21 * 5 ^ e2 := by
        have : e2 = 3 + (e2 - 3) := by omega
        rw [this, pow_add]
        have : 21 * (5 ^ 3 * 5 ^ (e2 - 3)) = 2625 * 5 ^ (e2 - 3) := by ring
        rw [this]
        exact dvd_mul_right 2625 _
      have hbig : 21 * 61 + 18 ≤ sumProp (21 * 5 ^ e2) := by
        have := sumProp_le_of_dvd hMpos hdvd2625
        rw [sumProp_2625] at this
        omega
      exact cov_qlift (by decide : Nat.Prime 61) (by decide) hnd h3M hMpos
        (cov_21_pow5 he2) hbig e3
  have hMpos : 0 < 21 * 5 ^ e2 * 61 ^ e3 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)
  have h3M : 3 ∣ 21 * 5 ^ e2 * 61 ^ e3 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have hnd67 : ¬ 67 ∣ 21 * 5 ^ e2 * 61 ^ e3 := by
    intro hdvd
    have hq : (67 : ℕ).Prime := by decide
    rcases hq.dvd_mul.1 hdvd with h215 | h61
    · rcases hq.dvd_mul.1 h215 with h21 | h5
      · exact absurd h21 (by decide)
      · exact absurd (hq.dvd_of_dvd_pow h5) (by decide)
    · exact absurd (hq.dvd_of_dvd_pow h61) (by decide)
  have hdvd52561 : 525 * 61 ∣ 21 * 5 ^ e2 * 61 ^ e3 := by
    have he2_eq : e2 = 2 + (e2 - 2) := by omega
    have he3_eq : e3 = 1 + (e3 - 1) := by omega
    rw [he2_eq, he3_eq, pow_add, pow_add]
    have : 21 * (5 ^ 2 * 5 ^ (e2 - 2)) * (61 ^ 1 * 61 ^ (e3 - 1)) =
        (525 * 61) * (5 ^ (e2 - 2) * 61 ^ (e3 - 1)) := by ring
    rw [this]
    exact dvd_mul_right _ _
  have hbig : 21 * 67 + 18 ≤ sumProp (21 * 5 ^ e2 * 61 ^ e3) := by
    have := sumProp_le_of_dvd hMpos hdvd52561
    rw [sumProp_525_61] at this
    omega
  exact cov_qlift (by decide : Nat.Prime 67) (by decide) hnd67 h3M hMpos h61 hbig e4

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
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 2]

def wheelB (q : ℕ) : Bool :=
  smallPrimes.all (fun p => q % p != 0)

theorem smallPrimes_lt69 : smallPrimes.all (fun p => 2 ≤ p && p < 69) = true := by decide

theorem wheelB_of_prime_ge69 {q : ℕ} (hq : q.Prime) (hle : 69 ≤ q) : wheelB q = true := by
  rw [wheelB, List.all_eq_true]
  intro p hp
  have hb := List.all_eq_true.1 smallPrimes_lt69 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd p hdvd with hp1 | hpq
  · omega
  · omega

def okB (u s : ℕ) : Bool :=
  !(s % 3 == 0) && !(s % 5 == 0) && (s < 2 * u) &&
  (let g := fastGcd 120 s u; g == 1 || g == 7)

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

theorem last_q_bounds {u s q e : ℕ} (hs18 : 18 ≤ s) (hdef : s < 2 * u) (hq : 2 ≤ q) (he : 1 ≤ e)
    (hab : 2 * u * q ^ e < s * sigmaPE q e)
    (hle17 : s * sigmaPE q e - 2 * u * q ^ e ≤ 17) :
    s ≤ (2 * u - s) * q + 17 ∧ (2 * u - s) * q < 2 * u := by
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
  have hlo : s ≤ delta * q + 17 := by
    cases e with
    | zero => omega
    | succ e' =>
      cases e' with
      | zero =>
        have hsig1 : sigmaPE q 1 = q + 1 := by simp [sigmaPE, Finset.sum_range_succ]; ring
        rw [hsig1, pow_one, h2u] at hle17 hab
        have h1 : (s + delta) * q = s * q + delta * q := by ring
        have h2 : s * (q + 1) = s * q + s := by ring
        rw [h1, h2] at hle17 hab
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
        rw [hpow1, hsig1, h2u, Nat.add_mul] at hle17 hab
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
        !(D == 2 || D == 14 || D == 17)
       else true) && lastE f u s q (pe * q) (q * sig + 1)
    else true

theorem lastE_sound : ∀ fuel u s q e pe sig,
    lastE fuel u s q pe sig = true →
    pe = q ^ e → sig = sigmaPE q e → 1 ≤ q →
    ∀ a, e ≤ a → u * q ^ a < NB → 2 * u * q ^ a < s * sigmaPE q a →
      let D := s * sigmaPE q a - 2 * u * q ^ a
      D ≠ 2 ∧ D ≠ 14 ∧ D ≠ 17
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
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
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
    qt.Prime → 69 ≤ qt → ∀ a, 1 ≤ a → u * qt ^ a < NB → 2 * u * qt ^ a < s * sigmaPE qt a →
      let D := s * sigmaPE qt a - 2 * u * qt ^ a
      D ≠ 2 ∧ D ≠ 14 ∧ D ≠ 17
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by simp [lastQ] at h
  | f + 1, u, s, q, qhi, qt, h, hle, hhi, hpar, hpr, h69, a, ha, hnb, hab => by
    have hnot : ¬ qhi < q := by omega
    unfold lastQ at h
    rw [if_neg hnot] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hw : wheelB q = true := wheelB_of_prime_ge69 hpr h69
      have hle1 := h.1
      rw [if_pos hw] at hle1
      have hsig1 : q + 1 = sigmaPE q 1 := by simp [sigmaPE, Finset.sum_range_succ]; ring
      exact lastE_sound 20 u s q 1 q (q + 1) hle1 (pow_one q).symm hsig1 (by omega)
        a ha hnb hab
    · have hnext : q + 2 ≤ qt := by omega
      have hpar2 : qt % 2 = (q + 2) % 2 := by omega
      exact lastQ_sound f u s (q + 2) qhi qt h.2 hnext hhi hpar2 hpr h69 a ha hnb hab

def chk1Start (u s qlo : ℕ) : ℕ :=
  let delta := 2 * u - s
  let lo0 := if s ≤ 17 then 0 else (s - 17 + delta - 1) / delta
  let qlo' := max qlo lo0
  if qlo' % 2 == 0 then qlo' + 1 else qlo'

def chk1Hi (u s : ℕ) : ℕ :=
  let delta := 2 * u - s
  min ((NB - 1) / u) ((s + delta - 1) / delta)

theorem chk1Start_le {u s qlo q : ℕ} (hlo : qlo ≤ q) (hs : s < 2 * u) (hodd : Odd q)
    (h17 : s ≤ (2 * u - s) * q + 17) :
    chk1Start u s qlo ≤ q ∧ q % 2 = (chk1Start u s qlo) % 2 := by
  set delta : ℕ := 2 * u - s
  have hdelta : 0 < delta := by omega
  have hlo0 : (if s ≤ 17 then 0 else (s - 17 + delta - 1) / delta) ≤ q := by
    split_ifs with hle17
    · omega
    · by_contra hgt
      have hdiv : q + 1 ≤ (s - 17 + delta - 1) / delta := by omega
      have hmul : delta * (q + 1) ≤ s - 17 + delta - 1 := by
        calc delta * (q + 1)
            ≤ delta * ((s - 17 + delta - 1) / delta) := Nat.mul_le_mul_left delta hdiv
          _ ≤ s - 17 + delta - 1 := Nat.mul_div_le _ delta
      have hexp : delta * (q + 1) = delta * q + delta := by ring
      omega
  set m : ℕ := max qlo (if s ≤ 17 then 0 else (s - 17 + delta - 1) / delta)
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
      69 ≤ qt → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2) := by
  intro rem u s qt a h h69 hpr ha hnb_q hok_qt hnb_a
  have hcond : (u * qt ^ (rem + 1) < NB && okRem u s qt (rem + 1)) = true := by
    simp [hnb_q, hok_qt]
  unfold qOne at h
  rw [if_pos hcond, if_pos (wheelB_of_prime_ge69 hpr h69)] at h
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
      69 ≤ q → q ≤ qt → qt < q + 2 * k → qt % 2 = q % 2 → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2)
  | 0, _, _, _, _, _, _, _, _, _, hlt, _, _, _, _, _, _ => by omega
  | k + 1, rem, u, s, q, qt, a, h, h69, hle, hlt, hpar, hpr, ha, hnb_q, hok_qt, hnb_a => by
    unfold qSub at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact qOne_sound next P hP rem u s q a h.1 h69 hpr ha hnb_q hok_qt hnb_a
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
      69 ≤ q → q ≤ qt → qt % 2 = q % 2 → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [qLoop] at h
  | f + 1, rem, u, s, q, qt, a, h, h69, hle, hpar, hpr, ha, hnb_q, hok_qt, hnb_a => by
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
    · exact qSub_sound next P hP 8 rem u s q qt a h.1 h69 hle hwin hpar hpr ha hnb_q hok_qt hnb_a
    · exact qLoop_sound next P hP f rem u s (q + 16) qt a h.2 (by omega) (by omega)
        (by omega) hpr ha hnb_q hok_qt hnb_a

def chk2 (u s qlo : ℕ) : Bool :=
  if okB u s then qLoop chk1 1 40 u s qlo else true

def chk3 (u s qlo : ℕ) : Bool :=
  if okB u s then qLoop chk2 2 40 u s qlo else true

def okL (u : ℕ) : Bool := u * u < 26 * NB

def nodeOK (u s qlo rem : ℕ) : Bool :=
  let thr := max qlo ((s - u - 18) / 21 + 1)
  !(u * thr ^ rem < NB && okRem u s thr rem)

theorem nodeOK_sound {u s qlo q rem : ℕ} (hok : nodeOK u s qlo rem = true)
    (hlo : qlo ≤ q) (hq2 : 2 ≤ q) (hq1 : 2 ≤ qlo)
    (hnb : u * q ^ rem < NB) (hokrem : okRem u s q rem = true) :
    u + 21 * q + 18 ≤ s := by
  by_contra hnot
  have hthr_le : max qlo ((s - u - 18) / 21 + 1) ≤ q := by
    apply max_le hlo
    by_cases hsu : s < u + 18
    · have : s - u - 18 = 0 := by omega
      rw [this]
      omega
    · have hlt : s - u - 18 < 21 * q := by omega
      have hdiv : (s - u - 18) / 21 < q := Nat.div_lt_of_lt_mul hlt
      omega
  set thr : ℕ := max qlo ((s - u - 18) / 21 + 1)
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
    qLoop (fun u1 s1 qnext => if okL u1 then lchk1 u1 s1 qnext else true) 1 40 u s qlo
  else true

def lchk3 (u s qlo : ℕ) : Bool :=
  if s < 2 * u then
    nodeOK u s qlo 3 &&
    qLoop (fun u1 s1 qnext => if okL u1 then lchk2 u1 s1 qnext else true) 2 40 u s qlo
  else true

def slotE4C : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, u23, s23, pe4, sig4 =>
    let u := u23 * pe4
    let s := s23 * sig4
    if u * 69 ^ 3 < NB then
      chk3 u s 69 &&
      slotE4C f u23 s23 (pe4 * 67) (67 * sig4 + 1)
    else true

def slotE3C : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, u2, s2, pe3, sig3 =>
    let u23 := u2 * pe3
    let s23 := s2 * sig3
    if u23 * 67 * 69 ^ 3 < NB then
      slotE4C 20 u23 s23 67 68 &&
      slotE3C f u2 s2 (pe3 * 61) (61 * sig3 + 1)
    else true

def slotE4L : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, u23, s23, pe4, sig4 =>
    let u := u23 * pe4
    let s := s23 * sig4
    if u * 69 ^ 3 < NB then
      (if okL u then lchk3 u s 69 else true) &&
      slotE4L f u23 s23 (pe4 * 67) (67 * sig4 + 1)
    else true

def slotE3L : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, u2, s2, pe3, sig3 =>
    let u23 := u2 * pe3
    let s23 := s2 * sig3
    if u23 * 67 * 69 ^ 3 < NB then
      slotE4L 20 u23 s23 67 68 &&
      slotE3L f u2 s2 (pe3 * 61) (61 * sig3 + 1)
    else true

def runChk (k : ℕ) : Bool :=
  slotE3C 20 (21 * 5 ^ k) (32 * sigmaPE 5 k) 61 62

def runLchk (k : ℕ) : Bool :=
  slotE3L 20 (21 * 5 ^ k) (32 * sigmaPE 5 k) 61 62

theorem chk_b1 : ([2, 3, 4, 5] : List ℕ).all runChk = true := by decide
theorem chk_b2 : ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List ℕ).all runChk = true := by decide
theorem lchk_b1 : ([2] : List ℕ).all runLchk = true := by decide
theorem lchk_b2 : ([3] : List ℕ).all runLchk = true := by decide
theorem lchk_b3 : ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List ℕ).all runLchk = true := by decide
theorem e2_bound_16 : NB ≤ 21 * 5 ^ 16 * 61 * 67 * 69 ^ 3 := by decide

theorem slotE4C_sound (fuel : ℕ) : ∀ u23 s23 k pe4 sig4 e4,
    slotE4C fuel u23 s23 pe4 sig4 = true →
    pe4 = 67 ^ k → sig4 = sigmaPE 67 k → k ≤ e4 →
    u23 * 67 ^ e4 * 69 ^ 3 < NB →
    chk3 (u23 * 67 ^ e4) (s23 * sigmaPE 67 e4) 69 = true := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [slotE4C] at h
  | succ f ih =>
    intro u23 s23 k pe4 sig4 e4 h hpe hsig hke hnb
    have hpow : 67 ^ k ≤ 67 ^ e4 := Nat.pow_le_pow_right (by decide) hke
    have hnb_k : u23 * 67 ^ k * 69 ^ 3 < NB := by
      have : u23 * 67 ^ k * 69 ^ 3 ≤ u23 * 67 ^ e4 * 69 ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      exact lt_of_le_of_lt this hnb
    unfold slotE4C at h
    rw [hpe, hsig] at h
    dsimp only at h
    rw [if_pos hnb_k] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hke with rfl | hlt
    · exact h.1
    · exact ih u23 s23 (k + 1) (67 ^ k * 67) (67 * sigmaPE 67 k + 1) e4 h.2
        (by rw [pow_succ]) (sigmaPE_succ_mul 67 k).symm (Nat.succ_le_of_lt hlt) hnb

theorem slotE3C_sound (fuel : ℕ) : ∀ u2 s2 k pe3 sig3 e3 e4,
    slotE3C fuel u2 s2 pe3 sig3 = true →
    pe3 = 61 ^ k → sig3 = sigmaPE 61 k → k ≤ e3 → 1 ≤ e4 →
    u2 * 61 ^ e3 * 67 ^ e4 * 69 ^ 3 < NB →
    chk3 (u2 * 61 ^ e3 * 67 ^ e4) (s2 * sigmaPE 61 e3 * sigmaPE 67 e4) 69 = true := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [slotE3C] at h
  | succ f ih =>
    intro u2 s2 k pe3 sig3 e3 e4 h hpe hsig hke he4 hnb
    have hpow3 : 61 ^ k ≤ 61 ^ e3 := Nat.pow_le_pow_right (by decide) hke
    have hpow4 : 67 ≤ 67 ^ e4 := le_trans (by decide : 67 ≤ 67 ^ 1) (Nat.pow_le_pow_right (by decide) he4)
    have hnb_k : u2 * 61 ^ k * 67 * 69 ^ 3 < NB := by
      have : u2 * 61 ^ k * 67 * 69 ^ 3 ≤ u2 * 61 ^ e3 * 67 ^ e4 * 69 ^ 3 := by
        calc u2 * 61 ^ k * 67 * 69 ^ 3
            ≤ u2 * 61 ^ e3 * 67 * 69 ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow3))
          _ ≤ u2 * 61 ^ e3 * 67 ^ e4 * 69 ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow4)
      exact lt_of_le_of_lt this hnb
    unfold slotE3C at h
    rw [hpe, hsig] at h
    dsimp only at h
    rw [if_pos hnb_k] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hke with rfl | hlt
    · have hsig1 : 68 = sigmaPE 67 1 := by simp [sigmaPE, Finset.sum_range_succ]
      exact slotE4C_sound 20 (u2 * 61 ^ k) (s2 * sigmaPE 61 k) 1 67 68 e4 h.1
        (pow_one 67).symm hsig1 he4 hnb
    · exact ih u2 s2 (k + 1) (61 ^ k * 61) (61 * sigmaPE 61 k + 1) e3 e4 h.2
        (by rw [pow_succ]) (sigmaPE_succ_mul 61 k).symm (Nat.succ_le_of_lt hlt) he4 hnb

theorem slotE4L_sound (fuel : ℕ) : ∀ u23 s23 k pe4 sig4 e4,
    slotE4L fuel u23 s23 pe4 sig4 = true →
    pe4 = 67 ^ k → sig4 = sigmaPE 67 k → k ≤ e4 →
    u23 * 67 ^ e4 * 69 ^ 3 < NB →
    (if okL (u23 * 67 ^ e4) then lchk3 (u23 * 67 ^ e4) (s23 * sigmaPE 67 e4) 69 else true) = true := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [slotE4L] at h
  | succ f ih =>
    intro u23 s23 k pe4 sig4 e4 h hpe hsig hke hnb
    have hpow : 67 ^ k ≤ 67 ^ e4 := Nat.pow_le_pow_right (by decide) hke
    have hnb_k : u23 * 67 ^ k * 69 ^ 3 < NB := by
      have : u23 * 67 ^ k * 69 ^ 3 ≤ u23 * 67 ^ e4 * 69 ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      exact lt_of_le_of_lt this hnb
    unfold slotE4L at h
    rw [hpe, hsig] at h
    dsimp only at h
    rw [if_pos hnb_k] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hke with rfl | hlt
    · exact h.1
    · exact ih u23 s23 (k + 1) (67 ^ k * 67) (67 * sigmaPE 67 k + 1) e4 h.2
        (by rw [pow_succ]) (sigmaPE_succ_mul 67 k).symm (Nat.succ_le_of_lt hlt) hnb

theorem slotE3L_sound (fuel : ℕ) : ∀ u2 s2 k pe3 sig3 e3 e4,
    slotE3L fuel u2 s2 pe3 sig3 = true →
    pe3 = 61 ^ k → sig3 = sigmaPE 61 k → k ≤ e3 → 1 ≤ e4 →
    u2 * 61 ^ e3 * 67 ^ e4 * 69 ^ 3 < NB →
    (if okL (u2 * 61 ^ e3 * 67 ^ e4) then
      lchk3 (u2 * 61 ^ e3 * 67 ^ e4) (s2 * sigmaPE 61 e3 * sigmaPE 67 e4) 69
     else true) = true := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [slotE3L] at h
  | succ f ih =>
    intro u2 s2 k pe3 sig3 e3 e4 h hpe hsig hke he4 hnb
    have hpow3 : 61 ^ k ≤ 61 ^ e3 := Nat.pow_le_pow_right (by decide) hke
    have hpow4 : 67 ≤ 67 ^ e4 := le_trans (by decide : 67 ≤ 67 ^ 1) (Nat.pow_le_pow_right (by decide) he4)
    have hnb_k : u2 * 61 ^ k * 67 * 69 ^ 3 < NB := by
      have : u2 * 61 ^ k * 67 * 69 ^ 3 ≤ u2 * 61 ^ e3 * 67 ^ e4 * 69 ^ 3 := by
        calc u2 * 61 ^ k * 67 * 69 ^ 3
            ≤ u2 * 61 ^ e3 * 67 * 69 ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow3))
          _ ≤ u2 * 61 ^ e3 * 67 ^ e4 * 69 ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow4)
      exact lt_of_le_of_lt this hnb
    unfold slotE3L at h
    rw [hpe, hsig] at h
    dsimp only at h
    rw [if_pos hnb_k] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hke with rfl | hlt
    · have hsig1 : 68 = sigmaPE 67 1 := by simp [sigmaPE, Finset.sum_range_succ]
      exact slotE4L_sound 20 (u2 * 61 ^ k) (s2 * sigmaPE 61 k) 1 67 68 e4 h.1
        (pow_one 67).symm hsig1 he4 hnb
    · exact ih u2 s2 (k + 1) (61 ^ k * 61) (61 * sigmaPE 61 k + 1) e3 e4 h.2
        (by rw [pow_succ]) (sigmaPE_succ_mul 61 k).symm (Nat.succ_le_of_lt hlt) he4 hnb

theorem run_checks_sound {e2 e3 e4 : ℕ} (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hnb : 21 * 5 ^ e2 * 61 ^ e3 * 67 ^ e4 * 69 ^ 3 < NB) :
    chk3 (21 * 5 ^ e2 * 61 ^ e3 * 67 ^ e4)
      (32 * sigmaPE 5 e2 * sigmaPE 61 e3 * sigmaPE 67 e4) 69 = true ∧
    (if okL (21 * 5 ^ e2 * 61 ^ e3 * 67 ^ e4) then
      lchk3 (21 * 5 ^ e2 * 61 ^ e3 * 67 ^ e4)
        (32 * sigmaPE 5 e2 * sigmaPE 61 e3 * sigmaPE 67 e4) 69
     else true) = true := by
  have he2_le15 : e2 ≤ 15 := by
    by_contra hgt
    have h16 : 16 ≤ e2 := by omega
    have hp2 : 5 ^ 16 ≤ 5 ^ e2 := Nat.pow_le_pow_right (by decide) h16
    have hp3 : 61 ≤ 61 ^ e3 := le_trans (by decide : 61 ≤ 61 ^ 1) (Nat.pow_le_pow_right (by decide) he3)
    have hp4 : 67 ≤ 67 ^ e4 := le_trans (by decide : 67 ≤ 67 ^ 1) (Nat.pow_le_pow_right (by decide) he4)
    have hge : NB ≤ 21 * 5 ^ e2 * 61 ^ e3 * 67 ^ e4 * 69 ^ 3 := by
      calc NB ≤ 21 * 5 ^ 16 * 61 * 67 * 69 ^ 3 := e2_bound_16
        _ ≤ 21 * 5 ^ e2 * 61 * 67 * 69 ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp2)))
        _ ≤ 21 * 5 ^ e2 * 61 ^ e3 * 67 * 69 ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp3))
        _ ≤ 21 * 5 ^ e2 * 61 ^ e3 * 67 ^ e4 * 69 ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp4)
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have hchk : runChk e2 = true := by
    by_cases h5 : e2 ≤ 5
    · have hm : e2 ∈ ([2, 3, 4, 5] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact List.all_eq_true.1 chk_b1 e2 hm
    · have hm : e2 ∈ ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact List.all_eq_true.1 chk_b2 e2 hm
  have hlchk : runLchk e2 = true := by
    by_cases h2 : e2 = 2
    · subst h2; exact List.all_eq_true.1 lchk_b1 2 (by simp)
    · by_cases h3 : e2 = 3
      · subst h3; exact List.all_eq_true.1 lchk_b2 3 (by simp)
      · have hm : e2 ∈ ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        exact List.all_eq_true.1 lchk_b3 e2 hm
  have hsig1 : 62 = sigmaPE 61 1 := by simp [sigmaPE, Finset.sum_range_succ]
  refine ⟨?_, ?_⟩
  · exact slotE3C_sound 20 (21 * 5 ^ e2) (32 * sigmaPE 5 e2) 1 61 62 e3 e4 hchk
      (pow_one 61).symm hsig1 he3 he4 hnb
  · exact slotE3L_sound 20 (21 * 5 ^ e2) (32 * sigmaPE 5 e2) 1 61 62 e3 e4 hlchk
      (pow_one 61).symm hsig1 he3 he4 hnb

theorem deep_noFail {u s q : ℕ} (_hq : 1 ≤ q) (h10k : 10000 ≤ u)
    (hinv : 992 * u ≤ 525 * s) (huq : u * q < NB) (hlarge : 26 * NB ≤ u * u) :
    u + 21 * q + 18 ≤ s := by
  by_contra hnot
  have hsle : s ≤ u + 21 * q + 17 := by omega
  have h525 : 467 * u ≤ 11025 * q + 8925 := by omega
  have hmul_u : 467 * (u * u) ≤ 11025 * (u * q) + 8925 * u := by nlinarith
  have h26 : 12142 * (u * u) < 11025 * (26 * NB) + 232050 * u := by omega
  have h232 : 232050 * u ≤ 24 * (u * u) := by nlinarith
  nlinarith

theorem inv_525 {e2 : ℕ} (he2 : 2 ≤ e2) : 31 * 5 ^ e2 ≤ 25 * sigmaPE 5 e2 := by
  have heq : e2 = 2 + (e2 - 2) := by omega
  rw [heq]
  induction (e2 - 2) with
  | zero => decide
  | succ k ih =>
    rw [← add_assoc, pow_succ', sigmaPE_succ_mul 5 (2 + k)]
    nlinarith

theorem okB_of_prefix {M s K n D : ℕ} (hn_eq : n = M * K) (hcop : M.Coprime K)
    (h3M : 3 ∣ M) (h5M : 5 ∣ M) (hM34 : M.Coprime 34) (hsM : s = sumDivs M)
    (hdefM : s < 2 * M) (hsn : sumDivs n = 2 * n + D)
    (hD : D = 2 ∨ D = 14 ∨ D = 17) :
    okB M s = true := by
  have hsdvd : s ∣ sumDivs n := by
    rw [hsM, hn_eq, sumDivs_mul_coprime hcop]
    exact dvd_mul_right _ _
  have hMdvd : M ∣ n := by rw [hn_eq]; exact dvd_mul_right _ _
  have hD_dvd_7_34 : D ∣ 7 * 34 := by
    rcases hD with rfl | rfl | rfl <;> decide
  have hnot3 : ¬ s % 3 = 0 := by
    intro hmod
    have h3s : 3 ∣ s := Nat.dvd_of_mod_eq_zero hmod
    have h3sn : 3 ∣ sumDivs n := dvd_trans h3s hsdvd
    have h3_2n : 3 ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans h3M hMdvd) 2
    have h3D : 3 ∣ D := (Nat.dvd_add_right h3_2n).1 (by rw [← hsn]; exact h3sn)
    rcases hD with rfl | rfl | rfl <;> revert h3D <;> decide
  have hnot5 : ¬ s % 5 = 0 := by
    intro hmod
    have h5s : 5 ∣ s := Nat.dvd_of_mod_eq_zero hmod
    have h5sn : 5 ∣ sumDivs n := dvd_trans h5s hsdvd
    have h5_2n : 5 ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans h5M hMdvd) 2
    have h5D : 5 ∣ D := (Nat.dvd_add_right h5_2n).1 (by rw [← hsn]; exact h5sn)
    rcases hD with rfl | rfl | rfl <;> revert h5D <;> decide
  have hg7 : Nat.gcd s M = 1 ∨ Nat.gcd s M = 7 := by
    set g := Nat.gcd s M
    have hgs : g ∣ s := Nat.gcd_dvd_left s M
    have hgM : g ∣ M := Nat.gcd_dvd_right s M
    have hgsn : g ∣ sumDivs n := dvd_trans hgs hsdvd
    have hg2n : g ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans hgM hMdvd) 2
    have hgD : g ∣ D := (Nat.dvd_add_right hg2n).1 (by rw [← hsn]; exact hgsn)
    have hg_mul : g ∣ 7 * 34 := dvd_trans hgD hD_dvd_7_34
    have hg_cop : g.Coprime 34 := hM34.coprime_dvd_left hgM
    have hg7_dvd : g ∣ 7 := hg_cop.dvd_of_dvd_mul_right hg_mul
    exact (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) g hg7_dvd)
  simp only [okB, fastGcd_eq, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hnot3, hnot5⟩, hdefM⟩, hg7⟩

end OddWeird470H4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hprimes, hpair⟩ n hlt hw hdef
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hxs
  rcases hxs with ⟨hx0, hx1, hx2, hx3, hx4⟩
  rcases x0 with ⟨p0, e0⟩
  rcases x1 with ⟨p1, e2⟩
  rcases x2 with ⟨p2, e2'⟩
  rcases x3 with ⟨p3, e3⟩
  rcases x4 with ⟨p4, e4⟩
  dsimp at hx0 hx1 hx2 hx3 hx4
  rcases hx0 with ⟨_, rfl, _, rfl⟩
  rcases hx1 with ⟨_, rfl, he2⟩
  rcases hx2 with ⟨_, rfl, _, rfl⟩
  rcases hx3 with ⟨_, rfl, he3⟩
  rcases hx4 with ⟨_, rfl, he4⟩
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hys_len
  rcases y1 with ⟨q1, a1⟩
  rcases y2 with ⟨q2, a2⟩
  rcases y3 with ⟨q3, a3⟩
  dsimp [List.foldr] at hys_fold
  rcases hys_fold with ⟨hq1_69, hq1_2, hq1_pr, hq1_odd, ha1,
    hq2_le, hq2_2, hq2_pr, hq2_odd, ha2, hq3_le, hq3_2, hq3_pr, hq3_odd, ha3, _⟩
  set u0 : ℕ := 21 * 5 ^ e2 * 61 ^ e3 * 67 ^ e4
  set u1 : ℕ := u0 * q1 ^ a1
  set u2 : ℕ := u1 * q2 ^ a2
  have hn_eq : n = u2 * q3 ^ a3 := by
    simp only [n, u2, u1, u0, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  have hp5 : (5 : ℕ).Prime := by decide
  have hp61 : (61 : ℕ).Prime := by decide
  have hp67 : (67 : ℕ).Prime := by decide
  have hu0_pos : 0 < u0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2))
      (pow_pos (by decide) e3)) (pow_pos (by decide) e4)
  have hu1_pos : 0 < u1 := Nat.mul_pos hu0_pos (pow_pos hq1_pr.pos a1)
  have hu2_pos : 0 < u2 := Nat.mul_pos hu1_pos (pow_pos hq2_pr.pos a2)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hu2_pos (pow_pos hq3_pr.pos a3)
  have h10k_0 : 10000 ≤ u0 := by
    have hp5_25 : 25 ≤ 5 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he2)
    have hp61_1 : 61 ≤ 61 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he3)
    have hp67_1 : 67 ≤ 67 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he4)
    have : 21 * 25 * 61 * 67 ≤ u0 := by
      dsimp only [u0]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 21 hp5_25) hp61_1) hp67_1
    exact le_trans (by decide : 10000 ≤ 21 * 25 * 61 * 67) this
  have h10k_1 : 10000 ≤ u1 := le_trans h10k_0 (Nat.le_mul_of_pos_right u0 (pow_pos hq1_pr.pos a1))
  have h10k_2 : 10000 ≤ u2 := le_trans h10k_1 (Nat.le_mul_of_pos_right u1 (pow_pos hq2_pr.pos a2))
  have hq2_69 : 69 ≤ q2 := le_trans hq1_69 (le_trans (Nat.le_add_right q1 2) hq2_le)
  have hq3_69 : 69 ≤ q3 := le_trans hq2_69 (le_trans (Nat.le_add_right q2 2) hq3_le)
  have hcop_q : ∀ {q : ℕ}, q.Prime → 69 ≤ q → ¬ q ∣ u0 := by
    intro q hq h69 hd
    rcases hq.dvd_mul.1 hd with h21561 | h67
    · rcases hq.dvd_mul.1 h21561 with h215 | h61
      · rcases hq.dvd_mul.1 h215 with h21 | h5
        · have h21' : q ∣ 3 * 7 := h21
          rcases hq.dvd_mul.1 h21' with h3 | h7
          · have hle := Nat.le_of_dvd (by decide) h3; exact absurd (le_trans h69 hle) (by decide)
          · have hle := Nat.le_of_dvd (by decide) h7; exact absurd (le_trans h69 hle) (by decide)
        · have hle := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h5); exact absurd (le_trans h69 hle) (by decide)
      · have hle := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h61); exact absurd (le_trans h69 hle) (by decide)
    · have hle := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h67); exact absurd (le_trans h69 hle) (by decide)
  have hq1_nd : ¬ q1 ∣ u0 := hcop_q hq1_pr hq1_69
  have hq2_nd : ¬ q2 ∣ u1 := by
    intro hd
    rcases hq2_pr.dvd_mul.1 hd with hu0d | hq1d
    · exact hcop_q hq2_pr hq2_69 hu0d
    · rcases hq1_pr.eq_one_or_self_of_dvd q2 (hq2_pr.dvd_of_dvd_pow hq1d) with h1 | hqeq
      · exact hq2_pr.ne_one h1
      · exact (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hq2_le).ne' hqeq
  have hq3_nd : ¬ q3 ∣ u2 := by
    intro hd
    rcases hq3_pr.dvd_mul.1 hd with hu1d | hq2d
    · rcases hq3_pr.dvd_mul.1 hu1d with hu0d | hq1d
      · exact hcop_q hq3_pr hq3_69 hu0d
      · rcases hq1_pr.eq_one_or_self_of_dvd q3 (hq3_pr.dvd_of_dvd_pow hq1d) with h1 | hqeq
        · exact hq3_pr.ne_one h1
        · exact (lt_trans (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hq2_le)
            (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hq3_le)).ne' hqeq
    · rcases hq2_pr.eq_one_or_self_of_dvd q3 (hq3_pr.dvd_of_dvd_pow hq2d) with h1 | hqeq
      · exact hq3_pr.ne_one h1
      · exact (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hq3_le).ne' hqeq
  have hs0_eq : OddWeird470H4.sumDivs u0 =
      32 * OddWeird470H4.sigmaPE 5 e2 * OddWeird470H4.sigmaPE 61 e3 * OddWeird470H4.sigmaPE 67 e4 := by
    have hc21_5 : (21 : ℕ).Coprime (5 ^ e2) := Nat.Coprime.pow_right e2 (by decide)
    have hc_215_61 : (21 * 5 ^ e2).Coprime (61 ^ e3) :=
      Nat.Coprime.pow_right e3 (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left e2 (by decide)))
    have hc_all_67 : (21 * 5 ^ e2 * 61 ^ e3).Coprime (67 ^ e4) :=
      Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left e2 (by decide)))
        (Nat.Coprime.pow_left e3 (by decide)))
    dsimp only [u0]
    rw [OddWeird470H4.sumDivs_mul_coprime hc_all_67,
        OddWeird470H4.sumDivs_mul_coprime hc_215_61,
        OddWeird470H4.sumDivs_mul_coprime hc21_5]
    have h21 : OddWeird470H4.sumDivs 21 = 32 := by decide
    rw [h21, OddWeird470H4.sumDivs_prime_pow hp5 e2,
        OddWeird470H4.sumDivs_prime_pow hp61 e3,
        OddWeird470H4.sumDivs_prime_pow hp67 e4]
  set s0 : ℕ := OddWeird470H4.sumDivs u0
  set s1 : ℕ := OddWeird470H4.sumDivs u1
  set s2 : ℕ := OddWeird470H4.sumDivs u2
  have hs1_eq : s1 = s0 * OddWeird470H4.sigmaPE q1 a1 :=
    OddWeird470H4.sumDivs_mul_prime_pow hq1_pr hq1_nd
  have hs2_eq : s2 = s1 * OddWeird470H4.sigmaPE q2 a2 :=
    OddWeird470H4.sumDivs_mul_prime_pow hq2_pr hq2_nd
  have hsn_eq : OddWeird470H4.sumDivs n = s2 * OddWeird470H4.sigmaPE q3 a3 := by
    rw [hn_eq]
    exact OddWeird470H4.sumDivs_mul_prime_pow hq3_pr hq3_nd
  have hinv0 : 992 * u0 ≤ 525 * s0 := by
    rw [hs0_eq]
    have h5 := OddWeird470H4.inv_525 he2
    have h61 := OddWeird470H4.pow_le_sigmaPE 61 e3
    have h67 := OddWeird470H4.pow_le_sigmaPE 67 e4
    calc 992 * (21 * 5 ^ e2 * 61 ^ e3 * 67 ^ e4)
        = (21 * 32) * (31 * 5 ^ e2) * 61 ^ e3 * 67 ^ e4 := by ring
      _ ≤ (21 * 32) * (25 * OddWeird470H4.sigmaPE 5 e2) * OddWeird470H4.sigmaPE 61 e3 *
            OddWeird470H4.sigmaPE 67 e4 := by
          apply Nat.mul_le_mul _ h67
          apply Nat.mul_le_mul _ h61
          exact Nat.mul_le_mul_left _ h5
      _ = 525 * (32 * OddWeird470H4.sigmaPE 5 e2 * OddWeird470H4.sigmaPE 61 e3 *
            OddWeird470H4.sigmaPE 67 e4) := by ring
  have hinv1 : 992 * u1 ≤ 525 * s1 := by
    rw [hs1_eq]
    calc 992 * (u0 * q1 ^ a1) = (992 * u0) * q1 ^ a1 := by ring
      _ ≤ (525 * s0) * OddWeird470H4.sigmaPE q1 a1 :=
        Nat.mul_le_mul hinv0 (OddWeird470H4.pow_le_sigmaPE q1 a1)
      _ = 525 * (s0 * OddWeird470H4.sigmaPE q1 a1) := by ring
  have hinv2 : 992 * u2 ≤ 525 * s2 := by
    rw [hs2_eq]
    calc 992 * (u1 * q2 ^ a2) = (992 * u1) * q2 ^ a2 := by ring
      _ ≤ (525 * s1) * OddWeird470H4.sigmaPE q2 a2 :=
        Nat.mul_le_mul hinv1 (OddWeird470H4.pow_le_sigmaPE q2 a2)
      _ = 525 * (s1 * OddWeird470H4.sigmaPE q2 a2) := by ring
  have hdef0 : s0 < 2 * u0 := by
    have hmem : u0 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact ⟨q1 ^ a1 * q2 ^ a2 * q3 ^ a3, by dsimp [u2, u1]; ring⟩
      · have hgt : 1 < q1 ^ a1 * q2 ^ a2 * q3 ^ a3 := by
          have h1 : 69 ≤ q1 ^ a1 := le_trans hq1_69 (Nat.le_self_pow ha1.ne' q1)
          have h23 : 69 ≤ q1 ^ a1 * q2 ^ a2 * q3 ^ a3 :=
            le_trans (le_trans h1 (Nat.le_mul_of_pos_right _ (pow_pos hq2_pr.pos a2)))
              (Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3))
          exact lt_of_lt_of_le (by decide : 1 < 69) h23
        rw [hn_eq]
        calc u0 = u0 * 1 := (mul_one u0).symm
          _ < u0 * (q1 ^ a1 * q2 ^ a2 * q3 ^ a3) := Nat.mul_lt_mul_of_pos_left hgt hu0_pos
          _ = u2 * q3 ^ a3 := by dsimp [u2, u1]; ring
    have hd := hdef u0 hmem
    change OddWeird470H4.sumProp u0 < u0 at hd
    dsimp only [s0]
    rw [OddWeird470H4.sumDivs_eq_sumProp_add u0]
    calc OddWeird470H4.sumProp u0 + u0 < u0 + u0 := Nat.add_lt_add_right hd u0
      _ = 2 * u0 := (two_mul u0).symm
  have hdef1 : s1 < 2 * u1 := by
    have hmem : u1 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact ⟨q2 ^ a2 * q3 ^ a3, by dsimp [u2]; ring⟩
      · have hgt : 1 < q2 ^ a2 * q3 ^ a3 := by
          have h2 : 69 ≤ q2 ^ a2 := le_trans hq2_69 (Nat.le_self_pow ha2.ne' q2)
          have h23 : 69 ≤ q2 ^ a2 * q3 ^ a3 :=
            le_trans h2 (Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3))
          exact lt_of_lt_of_le (by decide : 1 < 69) h23
        rw [hn_eq]
        calc u1 = u1 * 1 := (mul_one u1).symm
          _ < u1 * (q2 ^ a2 * q3 ^ a3) := Nat.mul_lt_mul_of_pos_left hgt hu1_pos
          _ = u2 * q3 ^ a3 := by dsimp [u2]; ring
    have hd := hdef u1 hmem
    change OddWeird470H4.sumProp u1 < u1 at hd
    dsimp only [s1]
    rw [OddWeird470H4.sumDivs_eq_sumProp_add u1]
    calc OddWeird470H4.sumProp u1 + u1 < u1 + u1 := Nat.add_lt_add_right hd u1
      _ = 2 * u1 := (two_mul u1).symm
  have hdef2 : s2 < 2 * u2 := by
    have hmem : u2 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact dvd_mul_right u2 _
      · have hgt : 1 < q3 ^ a3 :=
          lt_of_lt_of_le (by decide : 1 < 69) (le_trans hq3_69 (Nat.le_self_pow ha3.ne' q3))
        rw [hn_eq]
        calc u2 = u2 * 1 := (mul_one u2).symm
          _ < u2 * q3 ^ a3 := Nat.mul_lt_mul_of_pos_left hgt hu2_pos
    have hd := hdef u2 hmem
    change OddWeird470H4.sumProp u2 < u2 at hd
    dsimp only [s2]
    rw [OddWeird470H4.sumDivs_eq_sumProp_add u2]
    calc OddWeird470H4.sumProp u2 + u2 < u2 + u2 := Nat.add_lt_add_right hd u2
      _ = 2 * u2 := (two_mul u2).symm
  have hn_lt_NB : n < OddWeird470H4.NB := hlt
  have hu0_69 : u0 * 69 ^ 3 < OddWeird470H4.NB := by
    have h1 : 69 ≤ q1 ^ a1 := le_trans hq1_69 (Nat.le_self_pow ha1.ne' q1)
    have h2 : 69 ≤ q2 ^ a2 := le_trans hq2_69 (Nat.le_self_pow ha2.ne' q2)
    have h3 : 69 ≤ q3 ^ a3 := le_trans hq3_69 (Nat.le_self_pow ha3.ne' q3)
    have : u0 * 69 ^ 3 ≤ n := by
      rw [hn_eq]; dsimp only [u2, u1]
      calc u0 * 69 ^ 3 = u0 * 69 * 69 * 69 := by ring
        _ ≤ u0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u0 h1) h2) h3
    exact lt_of_le_of_lt this hlt
  have hchecks := OddWeird470H4.run_checks_sound he2 he3 he4 (by dsimp [u0] at hu0_69; exact hu0_69)
  have hchk3 : OddWeird470H4.chk3 u0 s0 69 = true := by
    simpa [u0, s0, hs0_eq] using hchecks.1
  have hlchk3_if : (if OddWeird470H4.okL u0 then OddWeird470H4.lchk3 u0 s0 69 else true) = true := by
    simpa [u0, s0, hs0_eq] using hchecks.2
  set D : ℕ := OddWeird470H4.sumProp n - n
  have hab_n : 2 * n < OddWeird470H4.sumDivs n := by
    rw [OddWeird470H4.sumDivs_eq_sumProp_add n]
    calc 2 * n = n + n := two_mul n
      _ < OddWeird470H4.sumProp n + n := Nat.add_lt_add_right hw.1 n
  have hD_eq : OddWeird470H4.sumDivs n = 2 * n + D := by
    have hle : n ≤ OddWeird470H4.sumProp n := le_of_lt hw.1
    rw [OddWeird470H4.sumDivs_eq_sumProp_add n]
    dsimp only [D]
    calc OddWeird470H4.sumProp n + n
        = (n + (OddWeird470H4.sumProp n - n)) + n := by rw [Nat.add_sub_of_le hle]
      _ = 2 * n + (OddWeird470H4.sumProp n - n) := by ring
  have h3_0 : 3 ∣ u0 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  have h5_0 : 5 ∣ u0 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (lt_of_lt_of_le (by decide : 0 < 2) he2).ne') 21) _) _
  have h3_1 : 3 ∣ u1 := dvd_mul_of_dvd_left h3_0 _
  have h5_1 : 5 ∣ u1 := dvd_mul_of_dvd_left h5_0 _
  have h3_2 : 3 ∣ u2 := dvd_mul_of_dvd_left h3_1 _
  have h5_2 : 5 ∣ u2 := dvd_mul_of_dvd_left h5_1 _
  have hy3 : OddWeird470H4.ysPred [(q1, a1), (q2, a2), (q3, a3)] q1 :=
    ⟨le_rfl, hq1_2, hq1_pr, hq1_odd, ha1,
      ⟨hq2_le, hq2_2, hq2_pr, hq2_odd, ha2,
        ⟨hq3_le, hq3_2, hq3_pr, hq3_odd, ha3, trivial⟩⟩⟩
  have hy2 : OddWeird470H4.ysPred [(q2, a2), (q3, a3)] q2 :=
    ⟨le_rfl, hq2_2, hq2_pr, hq2_odd, ha2,
      ⟨hq3_le, hq3_2, hq3_pr, hq3_odd, ha3, trivial⟩⟩
  have hokrem3 : OddWeird470H4.okRem u0 s0 q1 3 = true := by
    have hp_eq : OddWeird470H4.prodP [(q1, a1), (q2, a2), (q3, a3)] = q1 ^ a1 * q2 ^ a2 * q3 ^ a3 := by
      simp [OddWeird470H4.prodP]; ring
    have hs_eq : OddWeird470H4.prodS [(q1, a1), (q2, a2), (q3, a3)] =
        OddWeird470H4.sigmaPE q1 a1 * OddWeird470H4.sigmaPE q2 a2 * OddWeird470H4.sigmaPE q3 a3 := by
      simp [OddWeird470H4.prodS]; ring
    have hab3 : 2 * (u0 * OddWeird470H4.prodP [(q1, a1), (q2, a2), (q3, a3)]) <
        s0 * OddWeird470H4.prodS [(q1, a1), (q2, a2), (q3, a3)] := by
      rw [hp_eq, hs_eq]
      have hp_eq' : u0 * (q1 ^ a1 * q2 ^ a2 * q3 ^ a3) = n := by rw [hn_eq]; dsimp [u2, u1]; ring
      have hs_eq' : s0 * (OddWeird470H4.sigmaPE q1 a1 * OddWeird470H4.sigmaPE q2 a2 *
          OddWeird470H4.sigmaPE q3 a3) = OddWeird470H4.sumDivs n := by
        rw [hsn_eq, hs2_eq, hs1_eq]; ring
      rw [hp_eq', hs_eq']
      exact hab_n
    exact OddWeird470H4.okRem_of_abundant (le_trans (by decide : 2 ≤ 69) hq1_69) hy3 hab3
  have hokrem2 : OddWeird470H4.okRem u1 s1 q2 2 = true := by
    have hp_eq : OddWeird470H4.prodP [(q2, a2), (q3, a3)] = q2 ^ a2 * q3 ^ a3 := by
      simp [OddWeird470H4.prodP]
    have hs_eq : OddWeird470H4.prodS [(q2, a2), (q3, a3)] =
        OddWeird470H4.sigmaPE q2 a2 * OddWeird470H4.sigmaPE q3 a3 := by
      simp [OddWeird470H4.prodS]
    have hab2 : 2 * (u1 * OddWeird470H4.prodP [(q2, a2), (q3, a3)]) <
        s1 * OddWeird470H4.prodS [(q2, a2), (q3, a3)] := by
      rw [hp_eq, hs_eq]
      have hp_eq' : u1 * (q2 ^ a2 * q3 ^ a3) = n := by rw [hn_eq]; dsimp [u2]; ring
      have hs_eq' : s1 * (OddWeird470H4.sigmaPE q2 a2 * OddWeird470H4.sigmaPE q3 a3) =
          OddWeird470H4.sumDivs n := by rw [hsn_eq, hs2_eq]; ring
      rw [hp_eq', hs_eq']
      exact hab_n
    exact OddWeird470H4.okRem_of_abundant (le_trans (by decide : 2 ≤ 69) hq2_69) hy2 hab2
  have hu0_q1_3 : u0 * q1 ^ 3 < OddWeird470H4.NB := by
    have hq1_le1 : q1 ≤ q1 ^ a1 := Nat.le_self_pow ha1.ne' q1
    have hq2_le1 : q1 ≤ q2 ^ a2 :=
      le_trans (le_trans (Nat.le_add_right q1 2) hq2_le) (Nat.le_self_pow ha2.ne' q2)
    have hq3_le1 : q1 ≤ q3 ^ a3 :=
      le_trans (le_trans (Nat.le_add_right q1 2) (le_trans hq2_le (le_trans (Nat.le_add_right q2 2) hq3_le)))
        (Nat.le_self_pow ha3.ne' q3)
    have : u0 * q1 ^ 3 ≤ n := by
      rw [hn_eq]; dsimp [u2, u1]
      calc u0 * q1 ^ 3 = u0 * q1 * q1 * q1 := by ring
        _ ≤ u0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u0 hq1_le1) hq2_le1) hq3_le1
    exact lt_of_le_of_lt this hlt
  have hu0_a1_q12 : u0 * q1 ^ a1 * (q1 + 2) ^ 2 < OddWeird470H4.NB := by
    have hq2_le1 : q1 + 2 ≤ q2 ^ a2 := le_trans hq2_le (Nat.le_self_pow ha2.ne' q2)
    have hq3_le1 : q1 + 2 ≤ q3 ^ a3 :=
      le_trans hq2_le (le_trans (Nat.le_add_right q2 2) (le_trans hq3_le (Nat.le_self_pow ha3.ne' q3)))
    have : u0 * q1 ^ a1 * (q1 + 2) ^ 2 ≤ n := by
      rw [hn_eq]; dsimp [u2, u1]
      calc u0 * q1 ^ a1 * (q1 + 2) ^ 2 = (u0 * q1 ^ a1) * (q1 + 2) * (q1 + 2) := by ring
        _ ≤ (u0 * q1 ^ a1) * q2 ^ a2 * q3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (u0 * q1 ^ a1) hq2_le1) hq3_le1
    exact lt_of_le_of_lt this hlt
  have hu1_q2_2 : u1 * q2 ^ 2 < OddWeird470H4.NB := by
    have hq2_le1 : q2 ≤ q2 ^ a2 := Nat.le_self_pow ha2.ne' q2
    have hq3_le1 : q2 ≤ q3 ^ a3 :=
      le_trans (le_trans (Nat.le_add_right q2 2) hq3_le) (Nat.le_self_pow ha3.ne' q3)
    have : u1 * q2 ^ 2 ≤ n := by
      rw [hn_eq]; dsimp [u2]
      calc u1 * q2 ^ 2 = u1 * q2 * q2 := by ring
        _ ≤ u1 * q2 ^ a2 * q3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left u1 hq2_le1) hq3_le1
    exact lt_of_le_of_lt this hlt
  have hu1_a2_q22 : u1 * q2 ^ a2 * (q2 + 2) ^ 1 < OddWeird470H4.NB := by
    have hq3_le1 : q2 + 2 ≤ q3 ^ a3 := le_trans hq3_le (Nat.le_self_pow ha3.ne' q3)
    have : u1 * q2 ^ a2 * (q2 + 2) ^ 1 ≤ n := by
      rw [hn_eq, pow_one]; dsimp [u2]
      exact Nat.mul_le_mul_left (u1 * q2 ^ a2) hq3_le1
    exact lt_of_le_of_lt this hlt
  have hu2_q3 : u2 * q3 < OddWeird470H4.NB := by
    have hq3_le1 : q3 ≤ q3 ^ a3 := Nat.le_self_pow ha3.ne' q3
    have : u2 * q3 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul_left u2 hq3_le1
    exact lt_of_le_of_lt this hlt
  by_cases h18 : 18 ≤ D
  · have hcov0 : OddWeird470H4.Cov u0 := OddWeird470H4.cov_slot_prefix he2 he3 he4
    have hnoFail0 : u0 + 21 * q1 + 18 ≤ s0 := by
      by_cases hok0 : OddWeird470H4.okL u0 = true
      · simp only [hok0, ↓reduceIte, OddWeird470H4.lchk3, hdef0, Bool.and_eq_true] at hlchk3_if
        exact OddWeird470H4.nodeOK_sound hlchk3_if.1 hq1_69
          (le_trans (by decide : 2 ≤ 69) hq1_69) (by decide) hu0_q1_3 hokrem3
      · simp only [OddWeird470H4.okL, decide_eq_true_eq, not_lt] at hok0
        have hu0q1 : u0 * q1 < OddWeird470H4.NB := by
          have : u0 * q1 ≤ n := by
            rw [hn_eq]; dsimp [u2, u1]
            have h1 : q1 ≤ q1 ^ a1 := Nat.le_self_pow ha1.ne' q1
            have h2 : 1 ≤ q2 ^ a2 := Nat.one_le_pow a2 q2 hq2_pr.pos
            have h3 : 1 ≤ q3 ^ a3 := Nat.one_le_pow a3 q3 hq3_pr.pos
            calc u0 * q1 = u0 * q1 * 1 * 1 := by ring
              _ ≤ u0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u0 h1) h2) h3
          exact lt_of_le_of_lt this hlt
        exact OddWeird470H4.deep_noFail (Nat.one_le_of_lt hq1_2) h10k_0 hinv0 hu0q1 hok0
    have hbig0 : 21 * q1 + 18 ≤ OddWeird470H4.sumProp u0 := by
      have : (21 * q1 + 18) + u0 ≤ OddWeird470H4.sumProp u0 + u0 := by
        rw [← OddWeird470H4.sumDivs_eq_sumProp_add u0]
        calc (21 * q1 + 18) + u0 = u0 + 21 * q1 + 18 := by ring
          _ ≤ s0 := hnoFail0
      exact Nat.le_of_add_le_add_right this
    have hcov1 : OddWeird470H4.Cov u1 :=
      OddWeird470H4.cov_qlift hq1_pr (le_trans (by decide : 18 ≤ 69) hq1_69) hq1_nd h3_0 hu0_pos hcov0 hbig0 a1
    have hlchk2_if : (if OddWeird470H4.okL u1 then OddWeird470H4.lchk2 u1 s1 (q1 + 2) else true) = true := by
      by_cases hok0 : OddWeird470H4.okL u0 = true
      · simp only [hok0, ↓reduceIte, OddWeird470H4.lchk3, hdef0, Bool.and_eq_true] at hlchk3_if
        have hqloop := OddWeird470H4.qLoop_sound
          (fun u s qlo => if OddWeird470H4.okL u then OddWeird470H4.lchk2 u s qlo else true)
          (fun u s qlo => (if OddWeird470H4.okL u then OddWeird470H4.lchk2 u s qlo else true) = true)
          (fun _ _ _ h => h)
          40 2 u0 s0 69 q1 a1 hlchk3_if.2 (le_refl 69) hq1_69
          (by rw [Nat.odd_iff.1 hq1_odd]) hq1_pr ha1 hu0_q1_3 hokrem3 hu0_a1_q12
        simpa [u1, hs1_eq] using hqloop
      · simp only [OddWeird470H4.okL, decide_eq_true_eq, not_lt] at hok0
        have hok1_f : OddWeird470H4.okL u1 = false := by
          simp only [OddWeird470H4.okL, decide_eq_false_iff_not, not_lt]
          have : u0 ≤ u1 := Nat.le_mul_of_pos_right u0 (pow_pos hq1_pr.pos a1)
          exact le_trans hok0 (Nat.mul_le_mul this this)
        simp [hok1_f]
    have hnoFail1 : u1 + 21 * q2 + 18 ≤ s1 := by
      by_cases hok1 : OddWeird470H4.okL u1 = true
      · simp only [hok1, ↓reduceIte, OddWeird470H4.lchk2, hdef1, Bool.and_eq_true] at hlchk2_if
        exact OddWeird470H4.nodeOK_sound hlchk2_if.1 hq2_le
          (le_trans (by decide : 2 ≤ 69) hq2_69) (Nat.le_add_left 2 q1) hu1_q2_2 hokrem2
      · simp only [OddWeird470H4.okL, decide_eq_true_eq, not_lt] at hok1
        have hu1q2 : u1 * q2 < OddWeird470H4.NB := by
          have : u1 * q2 ≤ n := by
            rw [hn_eq]; dsimp [u2]
            have h2 : q2 ≤ q2 ^ a2 := Nat.le_self_pow ha2.ne' q2
            have h3 : 1 ≤ q3 ^ a3 := Nat.one_le_pow a3 q3 hq3_pr.pos
            calc u1 * q2 = u1 * q2 * 1 := by ring
              _ ≤ u1 * q2 ^ a2 * q3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left u1 h2) h3
          exact lt_of_le_of_lt this hlt
        exact OddWeird470H4.deep_noFail (Nat.one_le_of_lt hq2_2) h10k_1 hinv1 hu1q2 hok1
    have hbig1 : 21 * q2 + 18 ≤ OddWeird470H4.sumProp u1 := by
      have : (21 * q2 + 18) + u1 ≤ OddWeird470H4.sumProp u1 + u1 := by
        rw [← OddWeird470H4.sumDivs_eq_sumProp_add u1]
        calc (21 * q2 + 18) + u1 = u1 + 21 * q2 + 18 := by ring
          _ ≤ s1 := hnoFail1
      exact Nat.le_of_add_le_add_right this
    have hcov2 : OddWeird470H4.Cov u2 :=
      OddWeird470H4.cov_qlift hq2_pr (le_trans (by decide : 18 ≤ 69) hq2_69) hq2_nd h3_1 hu1_pos hcov1 hbig1 a2
    have hlchk1_if : (if OddWeird470H4.okL u2 then OddWeird470H4.lchk1 u2 s2 (q2 + 2) else true) = true := by
      by_cases hok1 : OddWeird470H4.okL u1 = true
      · simp only [hok1, ↓reduceIte, OddWeird470H4.lchk2, hdef1, Bool.and_eq_true] at hlchk2_if
        have hqloop := OddWeird470H4.qLoop_sound
          (fun u s qlo => if OddWeird470H4.okL u then OddWeird470H4.lchk1 u s qlo else true)
          (fun u s qlo => (if OddWeird470H4.okL u then OddWeird470H4.lchk1 u s qlo else true) = true)
          (fun _ _ _ h => h)
          40 1 u1 s1 (q1 + 2) q2 a2 hlchk2_if.2 (le_trans hq1_69 (Nat.le_add_right q1 2)) hq2_le
          (by rw [Nat.odd_iff.1 hq2_odd, Nat.add_mod_right q1 2, Nat.odd_iff.1 hq1_odd]) hq2_pr ha2 hu1_q2_2 hokrem2 hu1_a2_q22
        simpa [u2, hs2_eq] using hqloop
      · simp only [OddWeird470H4.okL, decide_eq_true_eq, not_lt] at hok1
        have hok2_f : OddWeird470H4.okL u2 = false := by
          simp only [OddWeird470H4.okL, decide_eq_false_iff_not, not_lt]
          have : u1 ≤ u2 := Nat.le_mul_of_pos_right u1 (pow_pos hq2_pr.pos a2)
          exact le_trans hok1 (Nat.mul_le_mul this this)
        simp [hok2_f]
    have hnoFail2 : u2 + 21 * q3 + 18 ≤ s2 := by
      by_cases hok2 : OddWeird470H4.okL u2 = true
      · simp only [hok2, ↓reduceIte, OddWeird470H4.lchk1] at hlchk1_if
        simp only [hdef2, ↓reduceIte] at hlchk1_if
        have hq3_le1 : q3 ≤ q3 ^ a3 := Nat.le_self_pow ha3.ne' q3
        have hrem1 : OddWeird470H4.okRem u2 s2 q3 1 = true := by
          simp only [OddWeird470H4.okRem, OddWeird470H4.remDen, OddWeird470H4.remNum, mul_one,
            decide_eq_true_eq]
          have hmul_sig : (q3 - 1) * OddWeird470H4.sigmaPE q3 a3 < q3 * q3 ^ a3 := by
            have hsig := OddWeird470H4.mul_sub_sigmaPE q3 a3 (Nat.one_le_of_lt hq3_2)
            rw [pow_succ'] at hsig
            exact Nat.lt_of_succ_le (le_of_eq hsig)
          have hmul : (2 * u2 * (q3 - 1)) * q3 ^ a3 < (s2 * q3) * q3 ^ a3 := by
            calc (2 * u2 * (q3 - 1)) * q3 ^ a3
                = 2 * (u2 * q3 ^ a3) * (q3 - 1) := by ring
              _ < OddWeird470H4.sumDivs n * (q3 - 1) :=
                Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq]; exact hab_n)
                  (Nat.sub_pos_of_lt (lt_trans (by decide : 1 < 2) hq3_2))
              _ = s2 * ((q3 - 1) * OddWeird470H4.sigmaPE q3 a3) := by rw [hsn_eq]; ring
              _ < s2 * (q3 * q3 ^ a3) := by
                have hs2_pos : 0 < s2 := by
                  refine Nat.pos_of_ne_zero (fun hs0 => ?_)
                  have hn_sum_pos : 0 < OddWeird470H4.sumDivs n :=
                    lt_of_le_of_lt (Nat.zero_le _) hab_n
                  rw [hsn_eq, hs0, zero_mul] at hn_sum_pos
                  exact Nat.lt_irrefl 0 hn_sum_pos
                exact Nat.mul_lt_mul_of_pos_left hmul_sig hs2_pos
              _ = (s2 * q3) * q3 ^ a3 := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        exact OddWeird470H4.nodeOK_sound hlchk1_if hq3_le
          (le_trans (by decide : 2 ≤ 69) hq3_69) (Nat.le_add_left 2 q2)
          (by simpa only [pow_one] using hu2_q3) hrem1
      · simp only [OddWeird470H4.okL, decide_eq_true_eq, not_lt] at hok2
        exact OddWeird470H4.deep_noFail (Nat.one_le_of_lt hq3_2) h10k_2 hinv2 hu2_q3 hok2
    have hbig2 : 21 * q3 + 18 ≤ OddWeird470H4.sumProp u2 := by
      have : (21 * q3 + 18) + u2 ≤ OddWeird470H4.sumProp u2 + u2 := by
        rw [← OddWeird470H4.sumDivs_eq_sumProp_add u2]
        calc (21 * q3 + 18) + u2 = u2 + 21 * q3 + 18 := by ring
          _ ≤ s2 := hnoFail2
      exact Nat.le_of_add_le_add_right this
    have hcovn : OddWeird470H4.Cov n := by
      rw [hn_eq]
      exact OddWeird470H4.cov_qlift hq3_pr (le_trans (by decide : 18 ≤ 69) hq3_69) hq3_nd h3_2 hu2_pos hcov2 hbig2 a3
    exact OddWeird470H4.not_weird_of_cov (by
      have : u0 ≤ n := by
        rw [hn_eq]; dsimp [u2, u1]
        have h1 : u0 ≤ u0 * q1 ^ a1 := Nat.le_mul_of_pos_right u0 (pow_pos hq1_pr.pos a1)
        have h2 : u0 * q1 ^ a1 ≤ u0 * q1 ^ a1 * q2 ^ a2 :=
          Nat.le_mul_of_pos_right _ (pow_pos hq2_pr.pos a2)
        have h3 : u0 * q1 ^ a1 * q2 ^ a2 ≤ u0 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 :=
          Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3)
        exact le_trans h1 (le_trans h2 h3)
      exact le_trans (le_trans (by decide : 18 ≤ 10000) h10k_0) this) hcovn hw h18
  · have hD_lt18 : D < 18 := lt_of_not_ge h18
    have hD_pos : 0 < D := Nat.sub_pos_of_lt hw.1
    have hD_cases : D = 2 ∨ D = 14 ∨ D = 17 := by
      by_contra hnot
      have hne2 : D ≠ 2 := fun h => hnot (Or.inl h)
      have hne14 : D ≠ 14 := fun h => hnot (Or.inr (Or.inl h))
      have hne17 : D ≠ 17 := fun h => hnot (Or.inr (Or.inr h))
      obtain ⟨T, hTsub, hTsum⟩ := OddWeird470H4.small_cov_525 hD_pos hD_lt18 hne2 hne14 hne17
      have h525_dvd : 525 ∣ n := by
        have he2_eq : e2 = 2 + (e2 - 2) := (Nat.add_sub_cancel' he2).symm
        have : 525 ∣ u0 := by
          dsimp [u0]
          rw [he2_eq, pow_add]
          exact ⟨5 ^ (e2 - 2) * 61 ^ e3 * 67 ^ e4, by ring⟩
        exact dvd_trans this (by rw [hn_eq]; dsimp [u2, u1]; exact ⟨q1 ^ a1 * q2 ^ a2 * q3 ^ a3, by ring⟩)
      have hTsub_n : T ⊆ n.properDivisors :=
        Finset.Subset.trans hTsub (OddWeird470H4.propDiv_subset_of_dvd hn_pos h525_dvd)
      exact hw.2 (OddWeird470H4.pseudoperfect_of_sumProp hn_pos hw.1 T hTsub_n hTsum)
    have hu0_34 : u0.Coprime 34 := by
      have hc21 : (21 : ℕ).Coprime 34 := by decide
      have hc5 : (5 ^ e2).Coprime 34 := Nat.Coprime.pow_left e2 (by decide)
      have hc61 : (61 ^ e3).Coprime 34 := Nat.Coprime.pow_left e3 (by decide)
      have hc67 : (67 ^ e4).Coprime 34 := Nat.Coprime.pow_left e4 (by decide)
      exact ((hc21.mul_left hc5).mul_left hc61).mul_left hc67
    have hcop_q_34 : ∀ {q : ℕ}, q.Prime → 69 ≤ q → q.Coprime 34 := by
      intro q hq h69
      have hq2 : q.Coprime 2 :=
        (Nat.coprime_primes hq (by decide : Nat.Prime 2)).2 (lt_of_lt_of_le (by decide : 2 < 69) h69).ne'
      have hq17 : q.Coprime 17 :=
        (Nat.coprime_primes hq (by decide : Nat.Prime 17)).2 (lt_of_lt_of_le (by decide : 17 < 69) h69).ne'
      exact Nat.Coprime.mul_right hq2 hq17
    have hq1_34 := hcop_q_34 hq1_pr hq1_69
    have hq2_34 := hcop_q_34 hq2_pr hq2_69
    have hu1_34 : u1.Coprime 34 := hu0_34.mul_left (Nat.Coprime.pow_left a1 hq1_34)
    have hu2_34 : u2.Coprime 34 := hu1_34.mul_left (Nat.Coprime.pow_left a2 hq2_34)
    have hcop_u0_tail : u0.Coprime (q1 ^ a1 * q2 ^ a2 * q3 ^ a3) := by
      have c1 : u0.Coprime (q1 ^ a1) := (hq1_pr.coprime_iff_not_dvd.2 hq1_nd).symm.pow_right a1
      have c2 : u0.Coprime (q2 ^ a2) := (hq2_pr.coprime_iff_not_dvd.2 (fun h => hcop_q hq2_pr hq2_69 h)).symm.pow_right a2
      have c3 : u0.Coprime (q3 ^ a3) := (hq3_pr.coprime_iff_not_dvd.2 (fun h => hcop_q hq3_pr hq3_69 h)).symm.pow_right a3
      exact (c1.mul_right c2).mul_right c3
    have hcop_u1_tail : u1.Coprime (q2 ^ a2 * q3 ^ a3) := by
      have c2 : u1.Coprime (q2 ^ a2) := (hq2_pr.coprime_iff_not_dvd.2 hq2_nd).symm.pow_right a2
      have c3 : u1.Coprime (q3 ^ a3) :=
        (hq3_pr.coprime_iff_not_dvd.2 (fun h => hq3_nd (dvd_mul_of_dvd_left h _))).symm.pow_right a3
      exact c2.mul_right c3
    have hcop_u2_tail : u2.Coprime (q3 ^ a3) :=
      (hq3_pr.coprime_iff_not_dvd.2 hq3_nd).symm.pow_right a3
    have hok0 : OddWeird470H4.okB u0 s0 = true :=
      OddWeird470H4.okB_of_prefix (by rw [hn_eq]; dsimp [u2, u1]; ring) hcop_u0_tail
        h3_0 h5_0 hu0_34 rfl hdef0 hD_eq hD_cases
    have hchk2 : OddWeird470H4.chk2 u1 s1 (q1 + 2) = true := by
      simp only [OddWeird470H4.chk3, hok0, ↓reduceIte] at hchk3
      have := OddWeird470H4.qLoop_sound OddWeird470H4.chk2
        (fun u s qlo => OddWeird470H4.chk2 u s qlo = true) (fun _ _ _ h => h)
        40 2 u0 s0 69 q1 a1 hchk3 (le_refl 69) hq1_69
        (by rw [Nat.odd_iff.1 hq1_odd]) hq1_pr ha1 hu0_q1_3 hokrem3 hu0_a1_q12
      simpa [u1, hs1_eq] using this
    have hok1 : OddWeird470H4.okB u1 s1 = true :=
      OddWeird470H4.okB_of_prefix (by rw [hn_eq]; dsimp [u2]; ring) hcop_u1_tail
        h3_1 h5_1 hu1_34 rfl hdef1 hD_eq hD_cases
    have hchk1 : OddWeird470H4.chk1 u2 s2 (q2 + 2) = true := by
      simp only [OddWeird470H4.chk2, hok1, ↓reduceIte] at hchk2
      have := OddWeird470H4.qLoop_sound OddWeird470H4.chk1
        (fun u s qlo => OddWeird470H4.chk1 u s qlo = true) (fun _ _ _ h => h)
        40 1 u1 s1 (q1 + 2) q2 a2 hchk2 (le_trans hq1_69 (Nat.le_add_right q1 2)) hq2_le
        (by rw [Nat.odd_iff.1 hq2_odd, Nat.add_mod_right q1 2, Nat.odd_iff.1 hq1_odd]) hq2_pr ha2 hu1_q2_2 hokrem2 hu1_a2_q22
      simpa [u2, hs2_eq] using this
    have hok2 : OddWeird470H4.okB u2 s2 = true :=
      OddWeird470H4.okB_of_prefix hn_eq hcop_u2_tail
        h3_2 h5_2 hu2_34 rfl hdef2 hD_eq hD_cases
    simp only [OddWeird470H4.chk1, hok2, ↓reduceIte] at hchk1
    have hs2_18 : 18 ≤ s2 := by
      have h525 : 525 * 18 ≤ 525 * s2 :=
        le_trans (by decide : 525 * 18 ≤ 992 * 10000) (le_trans (Nat.mul_le_mul_left 992 h10k_2) hinv2)
      exact Nat.le_of_mul_le_mul_left h525 (by decide)
    have hnb_n : u2 * q3 ^ a3 < OddWeird470H4.NB := by rw [← hn_eq]; exact hn_lt_NB
    have hab_n2 : 2 * u2 * q3 ^ a3 < s2 * OddWeird470H4.sigmaPE q3 a3 := by
      rw [mul_assoc, ← hn_eq, ← hsn_eq]; exact hab_n
    have hDeq2 : s2 * OddWeird470H4.sigmaPE q3 a3 - 2 * u2 * q3 ^ a3 = D := by
      have hlin : 2 * u2 * q3 ^ a3 = 2 * (u2 * q3 ^ a3) := mul_assoc 2 u2 (q3 ^ a3)
      rw [← hsn_eq, hD_eq, hn_eq, hlin, Nat.add_sub_cancel_left]
    have hle17 : s2 * OddWeird470H4.sigmaPE q3 a3 - 2 * u2 * q3 ^ a3 ≤ 17 := by
      rw [hDeq2]
      exact Nat.le_of_lt_succ hD_lt18
    have hqb := OddWeird470H4.last_q_bounds hs2_18 hdef2 (le_trans (by decide : 2 ≤ 69) hq3_69) ha3 hab_n2 hle17
    have hstart := OddWeird470H4.chk1Start_le hq3_le hdef2 hq3_odd hqb.1
    have hhi := OddWeird470H4.le_chk1Hi hu2_pos hdef2 hu2_q3 hqb.2
    have hbad := OddWeird470H4.lastQ_sound 20 u2 s2 (OddWeird470H4.chk1Start u2 s2 (q2 + 2))
      (OddWeird470H4.chk1Hi u2 s2) q3 hchk1 hstart.1 hhi hstart.2 hq3_pr hq3_69 a3 ha3 hnb_n hab_n2
    rw [hDeq2] at hbad
    rcases hD_cases with h2 | h14 | h17
    · exact hbad.1 h2
    · exact hbad.2.1 h14
    · exact hbad.2.2 h17


