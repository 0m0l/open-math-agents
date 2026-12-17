import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3.R1.H2.R1.H1.
Connective dispatch for q1 >= 99 and (q1 = 83, q2 >= 99), plus Cov 9225 (M = 37) with nodeOK + deep_noFail
and okB/chk4/chk3 across the remaining 5 small-prime branches (q1 in {79, 89, 97} and (83, 89), (83, 97)).
-/

namespace OddWeird470C349H1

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
  ∀ t : ℕ, 37 ≤ t → t + 37 ≤ sumProp N → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

theorem pseudoperfect_of_sumProp {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors) (hsum : ∑ d ∈ T, d = sumProp n - n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hlt : n < sumProp n := hab
  have h1 : (∑ d ∈ n.properDivisors \ T, d) + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  change (∑ d ∈ n.properDivisors \ T, d) + (∑ d ∈ T, d) = sumProp n at h1
  omega

theorem not_weird_of_cov {n : ℕ} (h37 : 37 ≤ n) (hcov : Cov n) (hw : n.Weird)
    (hge : 37 ≤ sumProp n - n) : False := by
  have hn : 0 < n := by omega
  have hab : n.Abundant := hw.1
  have hnp : ¬ n.Pseudoperfect := hw.2
  have hlt : n < sumProp n := hab
  have hbound : (sumProp n - n) + 37 ≤ sumProp n := by omega
  obtain ⟨T, hT, hsum⟩ := hcov (sumProp n - n) hge hbound
  exact hnp (pseudoperfect_of_sumProp hn hab T hT hsum)

theorem lift_mid {M p W : ℕ} (R0 : Finset ℕ) (hp : 2 ≤ p) (hcovM : Cov M)
    (hR0_sub : R0 ⊆ (M * p).properDivisors) (hR0_ndvd : ∀ r ∈ R0, ¬ p ∣ r)
    (hres : ∀ rem : ℕ, rem < p → ∃ R ⊆ R0, (∑ d ∈ R, d) % p = rem ∧ ∑ d ∈ R, d ≤ W)
    {t : ℕ} (ht_lo : 37 * p + W ≤ t) (ht_hi : t ≤ p * (sumProp M - 37)) :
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
  have h37p : 37 * p ≤ p * q := by omega
  have h37q : 37 ≤ q := by nlinarith
  have hsub37 : 37 ≤ sumProp M - 37 := by nlinarith
  have hq_hi : p * q ≤ p * (sumProp M - 37) := by omega
  have hq_le : q ≤ sumProp M - 37 := by nlinarith
  have hq_bound : q + 37 ≤ sumProp M := by omega
  obtain ⟨T0, hT0sub, hT0sum⟩ := hcovM q h37q hq_bound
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
    (hlow : ∀ t : ℕ, 37 ≤ t → t ≤ 37 * p + W → ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t)
    (_h74 : 74 ≤ sumProp M)
    (hcond : sumDivs M + 74 * p ≤ p * sumProp M) :
    Cov (M * p) := by
  have hp2 : 2 ≤ p := hp.two_le
  have htop : sumProp (M * p) ≤ 2 * p * (sumProp M - 37) := by
    have hmul := sumProp_mul_prime_le hM hp
    have hsub : p * (sumProp M - 37) + 37 * p = p * sumProp M := by
      rw [Nat.mul_sub_left_distrib]
      have h37p : 37 * p ≤ p * sumProp M := by nlinarith
      omega
    nlinarith
  have hmid : ∀ x : ℕ, 37 ≤ x → x ≤ p * (sumProp M - 37) →
      ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = x := by
    intro x hx37 hxhi
    by_cases hxlo : x ≤ 37 * p + W
    · exact hlow x hx37 hxlo
    · exact lift_mid R0 hp2 hcovM hR0_sub hR0_ndvd hres (by omega) hxhi
  intro t ht37 hthi
  by_cases htle : t ≤ p * (sumProp M - 37)
  · exact hmid t ht37 htle
  · set t' := sumProp (M * p) - t
    have hmul2 : 2 * p * (sumProp M - 37) = p * (sumProp M - 37) + p * (sumProp M - 37) := by ring
    have ht'37 : 37 ≤ t' := by omega
    have ht'hi : t' ≤ p * (sumProp M - 37) := by omega
    obtain ⟨U, hUsub, hUsum⟩ := hmid t' ht'37 ht'hi
    refine ⟨(M * p).properDivisors \ U, Finset.sdiff_subset, ?_⟩
    have hsum := Finset.sum_sdiff (f := fun x => x) hUsub
    change (∑ d ∈ (M * p).properDivisors \ U, d) + ∑ d ∈ U, d = sumProp (M * p) at hsum
    omega

theorem cov_lift_auto {M p W : ℕ} (R0 : Finset ℕ) (hM : 0 < M) (hp : p.Prime)
    (hcovM : Cov M) (hR0_sub : R0 ⊆ (M * p).properDivisors)
    (hR0_ndvd : ∀ r ∈ R0, ¬ p ∣ r)
    (hres : ∀ rem : ℕ, rem < p → ∃ R ⊆ R0, (∑ d ∈ R, d) % p = rem ∧ ∑ d ∈ R, d ≤ W)
    (hlow_bound : 37 * p + W + 37 ≤ sumProp M)
    (hcond : sumDivs M + 74 * p ≤ p * sumProp M) :
    Cov (M * p) := by
  have h74 : 74 ≤ sumProp M := by
    have := hp.two_le
    omega
  have hlow : ∀ t : ℕ, 37 ≤ t → t ≤ 37 * p + W →
      ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t := by
    intro t ht37 hthi
    have hMpos : 0 < M * p := Nat.mul_pos hM hp.pos
    have hsub : M.properDivisors ⊆ (M * p).properDivisors :=
      propDiv_subset_of_dvd hMpos (dvd_mul_right M p)
    obtain ⟨T, hT, hsum⟩ := hcovM t ht37 (by omega)
    exact ⟨T, Finset.Subset.trans hT hsub, hsum⟩
  exact cov_lift R0 hM hp hcovM hR0_sub hR0_ndvd hres hlow h74 hcond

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


def baseL9225 : List ℕ := [3075, 1845, 1025, 615, 369, 225, 205, 123, 75, 45, 41, 25, 15, 9, 5, 3, 1]
def smallL : List ℕ := [25, 15, 9, 5, 3, 1]

theorem baseL9225_nodup : baseL9225.Nodup := by decide
theorem smallL_nodup : smallL.Nodup := by decide
theorem baseL9225_prop_bool : baseL9225.all (fun d => d < 9225 && 9225 % d == 0) = true := by decide
theorem smallL_prop_bool : smallL.all (fun d => d < 9225 && 9225 % d == 0) = true := by decide

theorem baseL9225_prop : ∀ d ∈ baseL9225, d ∈ (9225 : ℕ).properDivisors := by
  intro d hd
  have hb := List.all_eq_true.1 baseL9225_prop_bool d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact mem_properDivisors_iff_mod.2 hb

theorem smallL_prop : ∀ d ∈ smallL, d ∈ (9225 : ℕ).properDivisors := by
  intro d hd
  have hb := List.all_eq_true.1 smallL_prop_bool d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact mem_properDivisors_iff_mod.2 hb

theorem sumDivs_9225 : sumDivs 9225 = 16926 := by
  have hsd225 : sumDivs 225 = 403 := by
    have hc : Nat.Coprime (3 ^ 2) (5 ^ 2) := by decide
    have h225 : (225 : ℕ) = 3 ^ 2 * 5 ^ 2 := by decide
    rw [h225, sumDivs_mul_coprime hc, sumDivs_prime_pow (by decide : Nat.Prime 3) 2,
        sumDivs_prime_pow (by decide : Nat.Prime 5) 2]
    decide
  have hc : Nat.Coprime 225 (41 ^ 1) := by decide
  have h9225 : (9225 : ℕ) = 225 * 41 ^ 1 := by decide
  rw [h9225, sumDivs_mul_coprime hc, hsd225, sumDivs_prime_pow (by decide : Nat.Prime 41) 1]
  decide

theorem sumProp_9225 : sumProp 9225 = 7701 := by
  have := sumDivs_eq_sumProp_add 9225
  rw [sumDivs_9225] at this
  omega

theorem baseL9225_cov_bool : allBits (maskOf baseL9225) 13 37 7628 = true := by decide
theorem smallL_cov_bool :
    ([1, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] : List ℕ).all
      (fun t => (maskOf smallL).testBit t) = true := by decide

theorem cov_9225 : Cov 9225 := by
  intro t ht37 hthi
  rw [sumProp_9225] at hthi
  have hbit : (maskOf baseL9225).testBit t = true :=
    allBits_sound 13 baseL9225_cov_bool ht37 (by omega) (by decide)
  obtain ⟨S, hsub, hsum⟩ := maskOf_sound baseL9225 t hbit
  obtain ⟨T, hTsub, hTsum⟩ := subset_of_sublist baseL9225_nodup baseL9225_prop hsub
  exact ⟨T, hTsub, hTsum.trans hsum⟩

theorem small_cov_9225 {D : ℕ} (h0 : 0 < D) (h37 : D < 37)
    (hne2 : D ≠ 2) (hne7 : D ≠ 7) (hne11 : D ≠ 11) (hne22 : D ≠ 22) (hne36 : D ≠ 36) :
    ∃ T ⊆ (9225 : ℕ).properDivisors, ∑ d ∈ T, d = D := by
  have hmem : D ∈ ([1, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hall := List.all_eq_true.1 smallL_cov_bool D hmem
  obtain ⟨S, hsub, hsum⟩ := maskOf_sound smallL D hall
  obtain ⟨T, hTsub, hTsum⟩ := subset_of_sublist smallL_nodup smallL_prop hsub
  exact ⟨T, hTsub, hTsum.trans hsum⟩

theorem cov_qlift {M q : ℕ} (hq : q.Prime) (hq37 : 37 ≤ q) (hqM : ¬ q ∣ M)
    (h3M : 3 ∣ M) (hMpos : 0 < M) (hcovM : Cov M) (hbig : 39 * q + 37 ≤ sumProp M) :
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
    have hsp : 39 * q + 37 ≤ sumProp (M * q ^ k) :=
      le_trans hbig (sumProp_le_of_dvd hMkpos (dvd_mul_right M (q ^ k)))
    have hlow : 37 * q + 2 * q + 37 ≤ sumProp (M * q ^ k) := by omega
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
    have hcond : sumDivs (M * q ^ k) + 74 * q ≤ q * sumProp (M * q ^ k) := by nlinarith
    have hstep := cov_lift_auto M.properDivisors hMkpos hq ih hR0_sub hR0_ndvd hres hlow hcond
    simpa [pow_succ, mul_assoc] using hstep

def R5 : Finset ℕ := {1, 3, 9}
theorem R5_res : ∀ rem : ℕ, rem < 5 → ∃ R ⊆ R5, (∑ d ∈ R, d) % 5 = rem ∧ ∑ d ∈ R, d ≤ 12 := by
  intro rem hrem
  have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨∅, Finset.empty_subset _, by decide, by decide⟩
  · refine ⟨{1}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 9}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3}, ?_, by decide, by decide⟩; decide
theorem R5_ndvd : ∀ r ∈ R5, ¬ 5 ∣ r := by decide

def R41 : Finset ℕ := {1, 3, 5, 9, 15, 25, 45}
theorem R41_res : ∀ rem : ℕ, rem < 41 → ∃ R ⊆ R41, (∑ d ∈ R, d) % 41 = rem ∧ ∑ d ∈ R, d ≤ 77 := by
  intro rem hrem
  have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 ∨ rem = 8 ∨ rem = 9 ∨ rem = 10 ∨ rem = 11 ∨ rem = 12 ∨ rem = 13 ∨ rem = 14 ∨ rem = 15 ∨ rem = 16 ∨ rem = 17 ∨ rem = 18 ∨ rem = 19 ∨ rem = 20 ∨ rem = 21 ∨ rem = 22 ∨ rem = 23 ∨ rem = 24 ∨ rem = 25 ∨ rem = 26 ∨ rem = 27 ∨ rem = 28 ∨ rem = 29 ∨ rem = 30 ∨ rem = 31 ∨ rem = 32 ∨ rem = 33 ∨ rem = 34 ∨ rem = 35 ∨ rem = 36 ∨ rem = 37 ∨ rem = 38 ∨ rem = 39 ∨ rem = 40 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨∅, Finset.empty_subset _, by decide, by decide⟩
  · refine ⟨{1}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 15, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 45}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 5}, ?_, by decide, by decide⟩; decide
  · refine ⟨{9}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 9}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 9, 15, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 9}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 9}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5, 9}, ?_, by decide, by decide⟩; decide
  · refine ⟨{15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 5, 9}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 5, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 15, 45}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 5, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{9, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 9, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 5, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 5, 9, 15}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 5, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{9, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 9, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 5, 9, 15, 45}, ?_, by decide, by decide⟩; decide
  · refine ⟨{3, 9, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{1, 3, 9, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{5, 9, 25}, ?_, by decide, by decide⟩; decide
  · refine ⟨{15, 25}, ?_, by decide, by decide⟩; decide
theorem R41_ndvd : ∀ r ∈ R41, ¬ 41 ∣ r := by decide

theorem cov_9225_pow5 (k : ℕ) : Cov (9225 * 5 ^ k) := by
  induction k with
  | zero => simpa using cov_9225
  | succ k ih =>
    have hM : 0 < 9225 * 5 ^ k := Nat.mul_pos (by decide) (pow_pos (by decide) k)
    have h3M : 3 ∣ 9225 * 5 ^ k := dvd_mul_of_dvd_left (by decide) _
    have h3lt : 3 < 9225 * 5 ^ k := by have hp1 : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide); omega
    have h9225_dvd : 9225 ∣ 9225 * 5 ^ k * 5 := dvd_mul_of_dvd_left (dvd_mul_right 9225 (5 ^ k)) 5
    have hR0_sub : R5 ⊆ (9225 * 5 ^ k * 5).properDivisors := by
      intro r hr
      have hr9225 : r ∈ (9225 : ℕ).properDivisors := by revert r hr; decide
      exact propDiv_subset_of_dvd (Nat.mul_pos hM (by decide)) h9225_dvd hr9225
    have hsp : 7701 ≤ sumProp (9225 * 5 ^ k) :=
      calc 7701 = sumProp 9225 := sumProp_9225.symm
        _ ≤ sumProp (9225 * 5 ^ k) := sumProp_le_of_dvd hM (dvd_mul_right 9225 (5 ^ k))
    have hcond : sumDivs (9225 * 5 ^ k) + 74 * 5 ≤ 5 * sumProp (9225 * 5 ^ k) := by
      have h4 := sumDivs_le_four_sumProp h3M h3lt
      omega
    have hstep := cov_lift_auto R5 hM (by decide : Nat.Prime 5) ih hR0_sub R5_ndvd R5_res (by omega) hcond
    simpa [pow_succ, mul_assoc] using hstep

theorem cov_slot_9225 {e5 e41 : ℕ} (he5 : 2 ≤ e5) (he41 : 1 ≤ e41) :
    Cov (9 * 5 ^ e5 * 41 ^ e41) := by
  have hbase : Cov (9 * 5 ^ e5 * 41 ^ 1) := by
    have heq : 9 * 5 ^ e5 * 41 ^ 1 = 9225 * 5 ^ (e5 - 2) := by
      have hp5 : 5 ^ e5 = 5 ^ 2 * 5 ^ (e5 - 2) := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
      rw [hp5]; ring
    rw [heq]; exact cov_9225_pow5 (e5 - 2)
  have hstep41 : ∀ k : ℕ, Cov (9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have hM : 0 < 9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k := by positivity
      have h3M : 3 ∣ 9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _
      have h9225 : 9225 ∣ 9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k := by
        have hp5 : 5 ^ e5 = 5 ^ 2 * 5 ^ (e5 - 2) := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
        rw [hp5]; exact ⟨5 ^ (e5 - 2) * 41 ^ k, by ring⟩
      have h3lt : 3 < 9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k := by
        have h1 := Nat.le_of_dvd hM h9225; omega
      have hR0_sub : R41 ⊆ (9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k * 41).properDivisors := by
        intro r hr
        have hr9225 : r ∈ (9225 : ℕ).properDivisors := by revert r hr; decide
        exact propDiv_subset_of_dvd (Nat.mul_pos hM (by decide)) (dvd_mul_of_dvd_left h9225 41) hr9225
      have hsp : 7701 ≤ sumProp (9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k) :=
        calc 7701 = sumProp 9225 := sumProp_9225.symm
          _ ≤ sumProp (9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k) := sumProp_le_of_dvd hM h9225
      have hcond : sumDivs (9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k) + 74 * 41 ≤
          41 * sumProp (9 * 5 ^ e5 * 41 ^ 1 * 41 ^ k) := by
        have h4 := sumDivs_le_four_sumProp h3M h3lt; omega
      have hs := cov_lift_auto R41 hM (by decide : Nat.Prime 41) ih hR0_sub R41_ndvd R41_res (by omega) hcond
      simpa [pow_succ, mul_assoc] using hs
  have hp41 : 41 ^ e41 = 41 ^ 1 * 41 ^ (e41 - 1) := by rw [← pow_add, show 1 + (e41 - 1) = e41 by omega]
  have heq : 9 * 5 ^ e5 * 41 ^ e41 = 9 * 5 ^ e5 * 41 ^ 1 * 41 ^ (e41 - 1) := by rw [hp41]; ring
  rw [heq]; exact hstep41 (e41 - 1)


theorem cov_slot_base {e5 e41 e43 e47 : ℕ}
    (he5 : 2 ≤ e5) (he41 : 1 ≤ e41) (_he43 : 1 ≤ e43) (_he47 : 1 ≤ e47) :
    Cov (9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47) := by
  set B1 := 9 * 5 ^ e5 * 41 ^ e41
  have hB1 : Cov B1 := cov_slot_9225 he5 he41
  have hB1_pos : 0 < B1 := by positivity
  have h3_B1 : 3 ∣ B1 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have h9225_B1 : 9225 ∣ B1 := by
    have hp5 : 5 ^ e5 = 5 ^ 2 * 5 ^ (e5 - 2) := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
    have hp41 : 41 ^ e41 = 41 ^ 1 * 41 ^ (e41 - 1) := by rw [← pow_add, show 1 + (e41 - 1) = e41 by omega]
    dsimp [B1]; rw [hp5, hp41]; exact ⟨5 ^ (e5 - 2) * 41 ^ (e41 - 1), by ring⟩
  have hsp_B1 : 7701 ≤ sumProp B1 :=
    calc 7701 = sumProp 9225 := sumProp_9225.symm
      _ ≤ sumProp B1 := sumProp_le_of_dvd hB1_pos h9225_B1
  have h43_nd : ¬ 43 ∣ B1 := by
    intro hd; have hp := (by decide : Nat.Prime 43)
    rcases hp.dvd_mul.1 hd with h1 | h41d
    · rcases hp.dvd_mul.1 h1 with h9d | h5d
      · exact absurd (Nat.le_of_dvd (by decide) h9d) (by decide)
      · exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5d)) (by decide)
    · exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h41d)) (by decide)
  have hB2 : Cov (B1 * 43 ^ e43) :=
    cov_qlift (by decide : Nat.Prime 43) (by decide) h43_nd h3_B1 hB1_pos hB1 (by omega) e43
  have hB2_pos : 0 < B1 * 43 ^ e43 := by positivity
  have h3_B2 : 3 ∣ B1 * 43 ^ e43 := dvd_mul_of_dvd_left h3_B1 _
  have hsp_B2 : 7701 ≤ sumProp (B1 * 43 ^ e43) :=
    le_trans hsp_B1 (sumProp_le_of_dvd hB2_pos (dvd_mul_right B1 _))
  have h47_nd : ¬ 47 ∣ B1 * 43 ^ e43 := by
    intro hd; have hp := (by decide : Nat.Prime 47)
    rcases hp.dvd_mul.1 hd with h1 | h43d
    · rcases hp.dvd_mul.1 h1 with h2 | h41d
      · rcases hp.dvd_mul.1 h2 with h9d | h5d
        · exact absurd (Nat.le_of_dvd (by decide) h9d) (by decide)
        · exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5d)) (by decide)
      · exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h41d)) (by decide)
    · exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h43d)) (by decide)
  exact cov_qlift (by decide : Nat.Prime 47) (by decide) h47_nd h3_B2 hB2_pos hB2 (by omega) e47

theorem sumProp_base_ge {e5 e41 e43 e47 : ℕ}
    (he5 : 2 ≤ e5) (he41 : 1 ≤ e41) (_he43 : 1 ≤ e43) (_he47 : 1 ≤ e47) :
    7701 ≤ sumProp (9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47) := by
  have hpos : 0 < 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 := by positivity
  have h9225 : 9225 ∣ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 := by
    have hp5 : 5 ^ e5 = 5 ^ 2 * 5 ^ (e5 - 2) := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
    have hp41 : 41 ^ e41 = 41 ^ 1 * 41 ^ (e41 - 1) := by rw [← pow_add, show 1 + (e41 - 1) = e41 by omega]
    rw [hp5, hp41]
    exact ⟨5 ^ (e5 - 2) * 41 ^ (e41 - 1) * 43 ^ e43 * 47 ^ e47, by ring⟩
  calc 7701 = sumProp 9225 := sumProp_9225.symm
    _ ≤ sumProp (9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47) := sumProp_le_of_dvd hpos h9225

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
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

def wheelB (q : ℕ) : Bool :=
  smallPrimes.all (fun p => q % p != 0)

theorem smallPrimes_lt83 : smallPrimes.all (fun p => 2 ≤ p && p < 83) = true := by decide

theorem wheelB_of_prime_ge83 {q : ℕ} (hq : q.Prime) (hle : 83 ≤ q) : wheelB q = true := by
  rw [wheelB, List.all_eq_true]
  intro p hp
  have hb := List.all_eq_true.1 smallPrimes_lt83 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd p hdvd with hp1 | hpq
  · omega
  · omega

def okB (u s : ℕ) : Bool :=
  (s < 2 * u) && (let g := fastGcd 120 s u; g == 1 || g == 3 || g == 9)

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

theorem last_q_bounds {u s q e : ℕ} (hs37 : 37 ≤ s) (hdef : s < 2 * u) (hq : 2 ≤ q) (he : 1 ≤ e)
    (hab : 2 * u * q ^ e < s * sigmaPE q e)
    (hle36 : s * sigmaPE q e - 2 * u * q ^ e ≤ 36) :
    s ≤ (2 * u - s) * q + 36 ∧ (2 * u - s) * q < 2 * u := by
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
  have hlo : s ≤ delta * q + 36 := by
    cases e with
    | zero => omega
    | succ e' =>
      cases e' with
      | zero =>
        have hsig1 : sigmaPE q 1 = q + 1 := by simp [sigmaPE, Finset.sum_range_succ]; ring
        rw [hsig1, pow_one, h2u] at hle36 hab
        have h1 : (s + delta) * q = s * q + delta * q := by ring
        have h2 : s * (q + 1) = s * q + s := by ring
        rw [h1, h2] at hle36 hab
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
        rw [hpow1, hsig1, h2u, Nat.add_mul] at hle36 hab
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
        !(D == 2 || D == 7 || D == 11 || D == 22 || D == 36)
       else true) && lastE f u s q (pe * q) (q * sig + 1)
    else true

theorem lastE_sound : ∀ fuel u s q e pe sig,
    lastE fuel u s q pe sig = true →
    pe = q ^ e → sig = sigmaPE q e → 1 ≤ q →
    ∀ a, e ≤ a → u * q ^ a < NB → 2 * u * q ^ a < s * sigmaPE q a →
      let D := s * sigmaPE q a - 2 * u * q ^ a
      D ≠ 2 ∧ D ≠ 7 ∧ D ≠ 11 ∧ D ≠ 22 ∧ D ≠ 36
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
      exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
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
    qt.Prime → 83 ≤ qt → ∀ a, 1 ≤ a → u * qt ^ a < NB → 2 * u * qt ^ a < s * sigmaPE qt a →
      let D := s * sigmaPE qt a - 2 * u * qt ^ a
      D ≠ 2 ∧ D ≠ 7 ∧ D ≠ 11 ∧ D ≠ 22 ∧ D ≠ 36
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by simp [lastQ] at h
  | f + 1, u, s, q, qhi, qt, h, hle, hhi, hpar, hpr, h83, a, ha, hnb, hab => by
    have hnot : ¬ qhi < q := by omega
    unfold lastQ at h
    rw [if_neg hnot] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hw : wheelB q = true := wheelB_of_prime_ge83 hpr h83
      have hle1 := h.1
      rw [if_pos hw] at hle1
      have hsig1 : q + 1 = sigmaPE q 1 := by simp [sigmaPE, Finset.sum_range_succ]; ring
      exact lastE_sound 20 u s q 1 q (q + 1) hle1 (pow_one q).symm hsig1 (by omega)
        a ha hnb hab
    · have hnext : q + 2 ≤ qt := by omega
      have hpar2 : qt % 2 = (q + 2) % 2 := by omega
      exact lastQ_sound f u s (q + 2) qhi qt h.2 hnext hhi hpar2 hpr h83 a ha hnb hab

def chk1Start (u s qlo : ℕ) : ℕ :=
  let delta := 2 * u - s
  let lo0 := if s ≤ 36 then 0 else (s - 36 + delta - 1) / delta
  let qlo' := max qlo lo0
  if qlo' % 2 == 0 then qlo' + 1 else qlo'

def chk1Hi (u s : ℕ) : ℕ :=
  let delta := 2 * u - s
  min ((NB - 1) / u) ((s + delta - 1) / delta)

theorem chk1Start_le {u s qlo q : ℕ} (hlo : qlo ≤ q) (hs : s < 2 * u) (hodd : Odd q)
    (h36 : s ≤ (2 * u - s) * q + 36) :
    chk1Start u s qlo ≤ q ∧ q % 2 = (chk1Start u s qlo) % 2 := by
  set delta : ℕ := 2 * u - s
  have hdelta : 0 < delta := by omega
  have hlo0 : (if s ≤ 36 then 0 else (s - 36 + delta - 1) / delta) ≤ q := by
    split_ifs with hle36
    · omega
    · by_contra hgt
      have hdiv : q + 1 ≤ (s - 36 + delta - 1) / delta := by omega
      have hmul : delta * (q + 1) ≤ s - 36 + delta - 1 := by
        calc delta * (q + 1)
            ≤ delta * ((s - 36 + delta - 1) / delta) := Nat.mul_le_mul_left delta hdiv
          _ ≤ s - 36 + delta - 1 := Nat.mul_div_le _ delta
      have hexp : delta * (q + 1) = delta * q + delta := by ring
      omega
  set m : ℕ := max qlo (if s ≤ 36 then 0 else (s - 36 + delta - 1) / delta)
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
  if s < 2 * u then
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
      83 ≤ qt → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2) := by
  intro rem u s qt a h h83 hpr ha hnb_q hok_qt hnb_a
  have hcond : (u * qt ^ (rem + 1) < NB && okRem u s qt (rem + 1)) = true := by
    simp [hnb_q, hok_qt]
  unfold qOne at h
  rw [if_pos hcond, if_pos (wheelB_of_prime_ge83 hpr h83)] at h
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
      83 ≤ q → q ≤ qt → qt < q + 2 * k → qt % 2 = q % 2 → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2)
  | 0, _, _, _, _, _, _, _, _, _, hlt, _, _, _, _, _, _ => by omega
  | k + 1, rem, u, s, q, qt, a, h, h83, hle, hlt, hpar, hpr, ha, hnb_q, hok_qt, hnb_a => by
    unfold qSub at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact qOne_sound next P hP rem u s q a h.1 h83 hpr ha hnb_q hok_qt hnb_a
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
      83 ≤ q → q ≤ qt → qt % 2 = q % 2 → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [qLoop] at h
  | f + 1, rem, u, s, q, qt, a, h, h83, hle, hpar, hpr, ha, hnb_q, hok_qt, hnb_a => by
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
    · exact qSub_sound next P hP 8 rem u s q qt a h.1 h83 hle hwin hpar hpr ha hnb_q hok_qt hnb_a
    · exact qLoop_sound next P hP f rem u s (q + 16) qt a h.2 (by omega) (by omega)
        (by omega) hpr ha hnb_q hok_qt hnb_a

def chk2 (u s qlo : ℕ) : Bool :=
  if okB u s then qLoop chk1 1 50 u s qlo else true

def chk3 (u s qlo : ℕ) : Bool :=
  if okB u s then qLoop chk2 2 20 u s qlo else true

def okL (u : ℕ) : Bool := u * u < 45 * NB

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
      83 ≤ q → q ≤ qt → qt % 2 = q % 2 → qt.Prime → 1 ≤ a →
      u * qt ^ (rem + 1) < NB → okRem u s qt (rem + 1) = true →
      u * qt ^ a * (qt + 2) ^ rem < NB →
      P (u * qt ^ a) (s * sigmaPE qt a) (qt + 2)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [qLoopL] at h
  | f + 1, rem, u, s, q, qt, a, h, h83, hle, hpar, hpr, ha, hnb_q, hok_qt, hnb_a => by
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
      · exact qSub_sound next P hP 8 rem u s q qt a h.1 h83 hle hwin hpar hpr ha hnb_q hok_qt hnb_a
      · exact qLoopL_sound next P hP hbig f rem u s (q + 16) qt a h.2 (by omega) (by omega)
          (by omega) hpr ha hnb_q hok_qt hnb_a
    · have hok_uqa : okL (u * qt ^ a) = false := by
        simp only [okL, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hok_uq ⊢
        have hqt_le : q ≤ qt ^ a := le_trans hle (Nat.le_self_pow (by omega) qt)
        have hle_u : u * q ≤ u * qt ^ a := Nat.mul_le_mul_left u hqt_le
        exact le_trans hok_uq (Nat.mul_le_mul hle_u hle_u)
      exact hbig _ _ _ hok_uqa

def nodeOK (u s qlo rem : ℕ) : Bool :=
  let thr := max qlo ((s - u - 37) / 39 + 1)
  !(u * thr ^ rem < NB && okRem u s thr rem)

theorem nodeOK_sound {u s qlo q rem : ℕ} (hok : nodeOK u s qlo rem = true)
    (hlo : qlo ≤ q) (hq2 : 2 ≤ q) (hq1 : 2 ≤ qlo)
    (hnb : u * q ^ rem < NB) (hokrem : okRem u s q rem = true) :
    u + 39 * q + 37 ≤ s := by
  by_contra hnot
  have hthr_le : max qlo ((s - u - 37) / 39 + 1) ≤ q := by
    apply max_le hlo
    by_cases hsu : s < u + 37
    · have : s - u - 37 = 0 := by omega
      rw [this]
      omega
    · have hlt : s - u - 37 < 39 * q := by omega
      have hdiv : (s - u - 37) / 39 < q := Nat.div_lt_of_lt_mul hlt
      omega
  set thr : ℕ := max qlo ((s - u - 37) / 39 + 1)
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
    qLoopL (fun u1 s1 qnext => if okL u1 then lchk1 u1 s1 qnext else true) 1 50 u s qlo
  else true

def lchk3 (u s qlo : ℕ) : Bool :=
  if s < 2 * u then
    nodeOK u s qlo 3 &&
    qLoopL (fun u1 s1 qnext => if okL u1 then lchk2 u1 s1 qnext else true) 2 20 u s qlo
  else true


def chk4 (u s qlo : ℕ) : Bool :=
  if okB u s then qLoop chk3 3 15 u s qlo else true

def lchk4 (u s qlo : ℕ) : Bool :=
  if s < 2 * u then
    nodeOK u s qlo 4 &&
    qLoopL (fun u1 s1 qnext => if okL u1 then lchk3 u1 s1 qnext else true) 3 15 u s qlo
  else true


def uBase (e5 e41 e43 e47 : ℕ) : ℕ := 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47
def sBase (e5 e41 e43 e47 : ℕ) : ℕ := 13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 47 e47

def boxChkA (q1 q0 : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (e5, e41, e43, e47, a1) := t
  let u := uBase e5 e41 e43 e47 * q1 ^ a1
  let s := sBase e5 e41 e43 e47 * sigmaPE q1 a1
  chk4 u s q0 && (if okL u then lchk4 u s q0 else true)

def boxChkB (q2 q0 : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (e5, e41, e43, e47, a1, a2) := t
  let u := uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2
  let s := sBase e5 e41 e43 e47 * sigmaPE 83 a1 * sigmaPE q2 a2
  chk3 u s q0 && (if okL u then lchk3 u s q0 else true)

def allGridA : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range' 2 6).flatMap fun e5 =>
    (List.range' 1 3).flatMap fun e41 =>
      (List.range' 1 3).flatMap fun e43 =>
        (List.range' 1 3).flatMap fun e47 =>
          (List.range' 1 3).map fun a1 => (e5, e41, e43, e47, a1)

def allGridB : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range' 2 6).flatMap fun e5 =>
    (List.range' 1 3).flatMap fun e41 =>
      (List.range' 1 3).flatMap fun e43 =>
        (List.range' 1 3).flatMap fun e47 =>
          (List.range' 1 3).flatMap fun a1 =>
            (List.range' 1 2).map fun a2 => (e5, e41, e43, e47, a1, a2)

def c79_seg0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 1, 1, 1), (2, 1, 1, 1, 2), (2, 1, 1, 1, 3), (2, 1, 1, 2, 1), (2, 1, 1, 2, 2), (2, 1, 1, 3, 1), (2, 1, 2, 1, 1), (2, 1, 2, 1, 2), (2, 1, 2, 2, 1), (2, 1, 3, 1, 1), (2, 2, 1, 1, 1), (2, 2, 1, 1, 2)]
def c79_seg1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 2, 1, 2, 1), (2, 2, 2, 1, 1), (2, 3, 1, 1, 1), (3, 1, 1, 1, 1), (3, 1, 1, 1, 2), (3, 1, 1, 2, 1), (3, 1, 2, 1, 1), (3, 1, 3, 1, 1), (3, 2, 1, 1, 1), (3, 2, 2, 1, 1), (3, 3, 1, 1, 1), (4, 1, 1, 1, 1)]
def c79_seg2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 1, 1, 1, 2), (4, 1, 1, 2, 1), (4, 1, 2, 1, 1), (4, 2, 1, 1, 1), (5, 1, 1, 1, 1), (5, 1, 1, 2, 1), (5, 1, 2, 1, 1), (5, 2, 1, 1, 1), (6, 1, 1, 1, 1), (7, 1, 1, 1, 1)]
def c79_live : List (ℕ × ℕ × ℕ × ℕ × ℕ) := c79_seg0 ++ c79_seg1 ++ c79_seg2
theorem c79_chk0 : c79_seg0.all (boxChkA 79 83) = true := by decide +kernel
theorem c79_chk1 : c79_seg1.all (boxChkA 79 83) = true := by decide +kernel
theorem c79_chk2 : c79_seg2.all (boxChkA 79 83) = true := by decide +kernel
theorem c79_allChk : c79_live.all (boxChkA 79 83) = true := by
  simp only [c79_live, List.all_append, c79_chk0, c79_chk1, c79_chk2, Bool.and_self]
theorem c79_cover : allGridA.filter (fun t =>
    let (e5, e41, e43, e47, a1) := t
    decide (uBase e5 e41 e43 e47 * 79 ^ a1 * 72370439 < NB)) = c79_live := by decide +kernel

def c89_seg0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 1, 1, 1), (2, 1, 1, 1, 2), (2, 1, 1, 2, 1), (2, 1, 1, 2, 2), (2, 1, 1, 3, 1), (2, 1, 2, 1, 1), (2, 1, 2, 1, 2), (2, 1, 2, 2, 1), (2, 1, 3, 1, 1), (2, 2, 1, 1, 1), (2, 2, 1, 1, 2), (2, 2, 1, 2, 1)]
def c89_seg1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 2, 2, 1, 1), (2, 3, 1, 1, 1), (3, 1, 1, 1, 1), (3, 1, 1, 1, 2), (3, 1, 1, 2, 1), (3, 1, 2, 1, 1), (3, 2, 1, 1, 1), (4, 1, 1, 1, 1), (4, 1, 1, 1, 2), (4, 1, 1, 2, 1), (4, 1, 2, 1, 1), (4, 2, 1, 1, 1)]
def c89_seg2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(5, 1, 1, 1, 1), (5, 1, 2, 1, 1), (5, 2, 1, 1, 1), (6, 1, 1, 1, 1), (7, 1, 1, 1, 1)]
def c89_live : List (ℕ × ℕ × ℕ × ℕ × ℕ) := c89_seg0 ++ c89_seg1 ++ c89_seg2
theorem c89_chk0 : c89_seg0.all (boxChkA 89 97) = true := by decide +kernel
theorem c89_chk1 : c89_seg1.all (boxChkA 89 97) = true := by decide +kernel
theorem c89_chk2 : c89_seg2.all (boxChkA 89 97) = true := by decide +kernel
theorem c89_allChk : c89_live.all (boxChkA 89 97) = true := by
  simp only [c89_live, List.all_append, c89_chk0, c89_chk1, c89_chk2, Bool.and_self]
theorem c89_cover : allGridA.filter (fun t =>
    let (e5, e41, e43, e47, a1) := t
    decide (uBase e5 e41 e43 e47 * 89 ^ a1 * 107972737 < NB)) = c89_live := by decide +kernel

def c97_seg0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 1, 1, 1), (2, 1, 1, 1, 2), (2, 1, 1, 2, 1), (2, 1, 1, 3, 1)]
def c97_seg1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 2, 1, 1), (2, 1, 2, 1, 2), (2, 1, 2, 2, 1), (2, 1, 3, 1, 1)]
def c97_seg2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 2, 1, 1, 1), (2, 2, 1, 1, 2), (2, 2, 1, 2, 1), (2, 2, 2, 1, 1)]
def c97_seg3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 3, 1, 1, 1), (3, 1, 1, 1, 1), (3, 1, 1, 1, 2), (3, 1, 1, 2, 1)]
def c97_seg4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(3, 1, 2, 1, 1), (3, 2, 1, 1, 1), (4, 1, 1, 1, 1), (4, 1, 1, 1, 2)]
def c97_seg5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 1, 1, 2, 1), (4, 1, 2, 1, 1), (4, 2, 1, 1, 1), (5, 1, 1, 1, 1)]
def c97_seg6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(6, 1, 1, 1, 1), (7, 1, 1, 1, 1)]
def c97_live : List (ℕ × ℕ × ℕ × ℕ × ℕ) := c97_seg0 ++ c97_seg1 ++ c97_seg2 ++ c97_seg3 ++ c97_seg4 ++ c97_seg5 ++ c97_seg6
theorem c97_chk0 : c97_seg0.all (boxChkA 97 101) = true := by decide +kernel
theorem c97_chk1 : c97_seg1.all (boxChkA 97 101) = true := by decide +kernel
theorem c97_chk2 : c97_seg2.all (boxChkA 97 101) = true := by decide +kernel
theorem c97_chk3 : c97_seg3.all (boxChkA 97 101) = true := by decide +kernel
theorem c97_chk4 : c97_seg4.all (boxChkA 97 101) = true := by decide +kernel
theorem c97_chk5 : c97_seg5.all (boxChkA 97 101) = true := by decide +kernel
theorem c97_chk6 : c97_seg6.all (boxChkA 97 101) = true := by decide +kernel
theorem c97_allChk : c97_live.all (boxChkA 97 101) = true := by
  simp only [c97_live, List.all_append, c97_chk0, c97_chk1, c97_chk2, c97_chk3, c97_chk4, c97_chk5, c97_chk6, Bool.and_self]
theorem c97_cover : allGridA.filter (fun t =>
    let (e5, e41, e43, e47, a1) := t
    decide (uBase e5 e41 e43 e47 * 97 ^ a1 * 121330189 < NB)) = c97_live := by decide +kernel

def c83_89_seg0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 1, 1, 1, 1), (2, 1, 1, 1, 1, 2), (2, 1, 1, 1, 2, 1), (2, 1, 1, 1, 3, 1), (2, 1, 1, 2, 1, 1), (2, 1, 1, 2, 1, 2), (2, 1, 1, 2, 2, 1), (2, 1, 1, 3, 1, 1), (2, 1, 2, 1, 1, 1), (2, 1, 2, 1, 1, 2), (2, 1, 2, 1, 2, 1), (2, 1, 2, 2, 1, 1)]
def c83_89_seg1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 3, 1, 1, 1), (2, 2, 1, 1, 1, 1), (2, 2, 1, 1, 1, 2), (2, 2, 1, 1, 2, 1), (2, 2, 1, 2, 1, 1), (2, 2, 2, 1, 1, 1), (2, 3, 1, 1, 1, 1), (3, 1, 1, 1, 1, 1), (3, 1, 1, 1, 1, 2), (3, 1, 1, 1, 2, 1), (3, 1, 1, 2, 1, 1), (3, 1, 2, 1, 1, 1)]
def c83_89_seg2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(3, 2, 1, 1, 1, 1), (4, 1, 1, 1, 1, 1), (4, 1, 1, 1, 1, 2), (4, 1, 1, 1, 2, 1), (4, 1, 1, 2, 1, 1), (4, 1, 2, 1, 1, 1), (4, 2, 1, 1, 1, 1), (5, 1, 1, 1, 1, 1), (5, 1, 1, 2, 1, 1), (5, 1, 2, 1, 1, 1), (5, 2, 1, 1, 1, 1), (6, 1, 1, 1, 1, 1)]
def c83_89_seg3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(7, 1, 1, 1, 1, 1)]
def c83_89_live : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := c83_89_seg0 ++ c83_89_seg1 ++ c83_89_seg2 ++ c83_89_seg3
theorem c83_89_chk0 : c83_89_seg0.all (boxChkB 89 97) = true := by decide +kernel
theorem c83_89_chk1 : c83_89_seg1.all (boxChkB 89 97) = true := by decide +kernel
theorem c83_89_chk2 : c83_89_seg2.all (boxChkB 89 97) = true := by decide +kernel
theorem c83_89_chk3 : c83_89_seg3.all (boxChkB 89 97) = true := by decide +kernel
theorem c83_89_allChk : c83_89_live.all (boxChkB 89 97) = true := by
  simp only [c83_89_live, List.all_append, c83_89_chk0, c83_89_chk1, c83_89_chk2, c83_89_chk3, Bool.and_self]
theorem c83_89_cover : allGridB.filter (fun t =>
    let (e5, e41, e43, e47, a1, a2) := t
    decide (uBase e5 e41 e43 e47 * 83 ^ a1 * 89 ^ a2 * 1009091 < NB)) = c83_89_live := by decide +kernel

def c83_97_seg0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 1, 1, 1, 1), (2, 1, 1, 1, 1, 2), (2, 1, 1, 1, 2, 1), (2, 1, 1, 2, 1, 1)]
def c83_97_seg1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 1, 2, 1, 2), (2, 1, 1, 2, 2, 1), (2, 1, 1, 3, 1, 1), (2, 1, 2, 1, 1, 1)]
def c83_97_seg2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 2, 1, 1, 2), (2, 1, 2, 1, 2, 1), (2, 1, 2, 2, 1, 1), (2, 1, 3, 1, 1, 1)]
def c83_97_seg3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 2, 1, 1, 1, 1), (2, 2, 1, 1, 1, 2), (2, 2, 1, 1, 2, 1), (2, 2, 1, 2, 1, 1)]
def c83_97_seg4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 2, 2, 1, 1, 1), (2, 3, 1, 1, 1, 1), (3, 1, 1, 1, 1, 1), (3, 1, 1, 1, 1, 2)]
def c83_97_seg5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(3, 1, 1, 1, 2, 1), (3, 1, 1, 2, 1, 1), (3, 1, 2, 1, 1, 1), (3, 2, 1, 1, 1, 1)]
def c83_97_seg6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 1, 1, 1, 1, 1), (4, 1, 1, 1, 1, 2), (4, 1, 1, 1, 2, 1), (4, 1, 1, 2, 1, 1)]
def c83_97_seg7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 1, 2, 1, 1, 1), (4, 2, 1, 1, 1, 1), (5, 1, 1, 1, 1, 1), (5, 1, 1, 2, 1, 1)]
def c83_97_seg8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(5, 1, 2, 1, 1, 1), (5, 2, 1, 1, 1, 1), (6, 1, 1, 1, 1, 1), (7, 1, 1, 1, 1, 1)]
def c83_97_live : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := c83_97_seg0 ++ c83_97_seg1 ++ c83_97_seg2 ++ c83_97_seg3 ++ c83_97_seg4 ++ c83_97_seg5 ++ c83_97_seg6 ++ c83_97_seg7 ++ c83_97_seg8
theorem c83_97_chk0 : c83_97_seg0.all (boxChkB 97 101) = true := by decide +kernel
theorem c83_97_chk1 : c83_97_seg1.all (boxChkB 97 101) = true := by decide +kernel
theorem c83_97_chk2 : c83_97_seg2.all (boxChkB 97 101) = true := by decide +kernel
theorem c83_97_chk3 : c83_97_seg3.all (boxChkB 97 101) = true := by decide +kernel
theorem c83_97_chk4 : c83_97_seg4.all (boxChkB 97 101) = true := by decide +kernel
theorem c83_97_chk5 : c83_97_seg5.all (boxChkB 97 101) = true := by decide +kernel
theorem c83_97_chk6 : c83_97_seg6.all (boxChkB 97 101) = true := by decide +kernel
theorem c83_97_chk7 : c83_97_seg7.all (boxChkB 97 101) = true := by decide +kernel
theorem c83_97_chk8 : c83_97_seg8.all (boxChkB 97 101) = true := by decide +kernel
theorem c83_97_allChk : c83_97_live.all (boxChkB 97 101) = true := by
  simp only [c83_97_live, List.all_append, c83_97_chk0, c83_97_chk1, c83_97_chk2, c83_97_chk3, c83_97_chk4, c83_97_chk5, c83_97_chk6, c83_97_chk7, c83_97_chk8, Bool.and_self]
theorem c83_97_cover : allGridB.filter (fun t =>
    let (e5, e41, e43, e47, a1, a2) := t
    decide (uBase e5 e41 e43 e47 * 83 ^ a1 * 97 ^ a2 * 1113121 < NB)) = c83_97_live := by decide +kernel

theorem runA_sound {q1 q0 tail : ℕ} {live : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcov : allGridA.filter (fun t =>
      let (e5, e41, e43, e47, a1) := t
      decide (uBase e5 e41 e43 e47 * q1 ^ a1 * tail < NB)) = live)
    (hall : live.all (boxChkA q1 q0) = true)
    (hb5  : NB ≤ 9 * 5 ^ 8 * 41 * 43 * 47 * q1 * tail)
    (hb41 : NB ≤ 9 * 5 ^ 2 * 41 ^ 4 * 43 * 47 * q1 * tail)
    (hb43 : NB ≤ 9 * 5 ^ 2 * 41 * 43 ^ 4 * 47 * q1 * tail)
    (hb47 : NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 ^ 4 * q1 * tail)
    (hba1 : NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 * q1 ^ 4 * tail)
    (hq1 : 1 ≤ q1)
    {e5 e41 e43 e47 a1 : ℕ}
    (he5 : 2 ≤ e5) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47) (ha1 : 1 ≤ a1)
    (hnb : uBase e5 e41 e43 e47 * q1 ^ a1 * tail < NB) :
    chk4 (uBase e5 e41 e43 e47 * q1 ^ a1) (sBase e5 e41 e43 e47 * sigmaPE q1 a1) q0 = true ∧
    (if okL (uBase e5 e41 e43 e47 * q1 ^ a1) then
      lchk4 (uBase e5 e41 e43 e47 * q1 ^ a1) (sBase e5 e41 e43 e47 * sigmaPE q1 a1) q0
     else true) = true := by
  have hp5 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5
  have hp41 : 41 ≤ 41 ^ e41 := Nat.le_self_pow (by omega) 41
  have hp43 : 43 ≤ 43 ^ e43 := Nat.le_self_pow (by omega) 43
  have hp47 : 47 ≤ 47 ^ e47 := Nat.le_self_pow (by omega) 47
  have hpa1 : q1 ≤ q1 ^ a1 := Nat.le_self_pow (by omega) q1
  have he5_le : e5 ≤ 7 := by
    by_contra hgt
    have hpow : 5 ^ 8 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * q1 ^ a1 * tail := by
      calc NB ≤ 9 * 5 ^ 8 * 41 * 43 * 47 * q1 * tail := hb5
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * q1 ^ a1 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have he41_le : e41 ≤ 3 := by
    by_contra hgt
    have hpow : 41 ^ 4 ≤ 41 ^ e41 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * q1 ^ a1 * tail := by
      calc NB ≤ 9 * 5 ^ 2 * 41 ^ 4 * 43 * 47 * q1 * tail := hb41
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * q1 ^ a1 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have he43_le : e43 ≤ 3 := by
    by_contra hgt
    have hpow : 43 ^ 4 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * q1 ^ a1 * tail := by
      calc NB ≤ 9 * 5 ^ 2 * 41 * 43 ^ 4 * 47 * q1 * tail := hb43
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * q1 ^ a1 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have he47_le : e47 ≤ 3 := by
    by_contra hgt
    have hpow : 47 ^ 4 ≤ 47 ^ e47 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * q1 ^ a1 * tail := by
      calc NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 ^ 4 * q1 * tail := hb47
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * q1 ^ a1 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have ha1_le : a1 ≤ 3 := by
    by_contra hgt
    have hpow : q1 ^ 4 ≤ q1 ^ a1 := Nat.pow_le_pow_right hq1 (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * q1 ^ a1 * tail := by
      calc NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 * q1 ^ 4 * tail := hba1
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * q1 ^ a1 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have hmem_grid : (e5, e41, e43, e47, a1) ∈ allGridA := by
    simp only [allGridA, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact ⟨e5, ⟨he5, by omega⟩, e41, ⟨he41, by omega⟩, e43, ⟨he43, by omega⟩, e47, ⟨he47, by omega⟩, a1, ⟨ha1, by omega⟩, rfl⟩
  have hmem_live : (e5, e41, e43, e47, a1) ∈ live := by
    rw [← hcov]
    exact List.mem_filter.mpr ⟨hmem_grid, decide_eq_true hnb⟩
  have hbox := List.all_eq_true.1 hall (e5, e41, e43, e47, a1) hmem_live
  simp only [boxChkA, Bool.and_eq_true] at hbox
  exact hbox

theorem runB_sound {q2 q0 tail : ℕ} {live : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcov : allGridB.filter (fun t =>
      let (e5, e41, e43, e47, a1, a2) := t
      decide (uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * tail < NB)) = live)
    (hall : live.all (boxChkB q2 q0) = true)
    (hb5  : NB ≤ 9 * 5 ^ 8 * 41 * 43 * 47 * 83 * q2 * tail)
    (hb41 : NB ≤ 9 * 5 ^ 2 * 41 ^ 4 * 43 * 47 * 83 * q2 * tail)
    (hb43 : NB ≤ 9 * 5 ^ 2 * 41 * 43 ^ 4 * 47 * 83 * q2 * tail)
    (hb47 : NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 ^ 4 * 83 * q2 * tail)
    (hba1 : NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 * 83 ^ 4 * q2 * tail)
    (hba2 : NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 * 83 * q2 ^ 3 * tail)
    (hq2 : 1 ≤ q2)
    {e5 e41 e43 e47 a1 a2 : ℕ}
    (he5 : 2 ≤ e5) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hnb : uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * tail < NB) :
    chk3 (uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2) (sBase e5 e41 e43 e47 * sigmaPE 83 a1 * sigmaPE q2 a2) q0 = true ∧
    (if okL (uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2) then
      lchk3 (uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2) (sBase e5 e41 e43 e47 * sigmaPE 83 a1 * sigmaPE q2 a2) q0
     else true) = true := by
  have hp5 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5
  have hp41 : 41 ≤ 41 ^ e41 := Nat.le_self_pow (by omega) 41
  have hp43 : 43 ≤ 43 ^ e43 := Nat.le_self_pow (by omega) 43
  have hp47 : 47 ≤ 47 ^ e47 := Nat.le_self_pow (by omega) 47
  have hpa1 : 83 ≤ 83 ^ a1 := Nat.le_self_pow (by omega) 83
  have hpa2 : q2 ≤ q2 ^ a2 := Nat.le_self_pow (by omega) q2
  have he5_le : e5 ≤ 7 := by
    by_contra hgt
    have hpow : 5 ^ 8 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * tail := by
      calc NB ≤ 9 * 5 ^ 8 * 41 * 43 * 47 * 83 * q2 * tail := hb5
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * 83 ^ a1 * q2 ^ a2 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have he41_le : e41 ≤ 3 := by
    by_contra hgt
    have hpow : 41 ^ 4 ≤ 41 ^ e41 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * tail := by
      calc NB ≤ 9 * 5 ^ 2 * 41 ^ 4 * 43 * 47 * 83 * q2 * tail := hb41
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * 83 ^ a1 * q2 ^ a2 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have he43_le : e43 ≤ 3 := by
    by_contra hgt
    have hpow : 43 ^ 4 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * tail := by
      calc NB ≤ 9 * 5 ^ 2 * 41 * 43 ^ 4 * 47 * 83 * q2 * tail := hb43
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * 83 ^ a1 * q2 ^ a2 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have he47_le : e47 ≤ 3 := by
    by_contra hgt
    have hpow : 47 ^ 4 ≤ 47 ^ e47 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * tail := by
      calc NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 ^ 4 * 83 * q2 * tail := hb47
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * 83 ^ a1 * q2 ^ a2 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have ha1_le : a1 ≤ 3 := by
    by_contra hgt
    have hpow : 83 ^ 4 ≤ 83 ^ a1 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * tail := by
      calc NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 * 83 ^ 4 * q2 * tail := hba1
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * 83 ^ a1 * q2 ^ a2 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have ha2_le : a2 ≤ 2 := by
    by_contra hgt
    have hpow : q2 ^ 3 ≤ q2 ^ a2 := Nat.pow_le_pow_right hq2 (by omega)
    have hge : NB ≤ uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * tail := by
      calc NB ≤ 9 * 5 ^ 2 * 41 * 43 * 47 * 83 * q2 ^ 3 * tail := hba2
        _ ≤ 9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47 * 83 ^ a1 * q2 ^ a2 * tail := by gcongr
    exact absurd (lt_of_le_of_lt hge hnb) (lt_irrefl NB)
  have hmem_grid : (e5, e41, e43, e47, a1, a2) ∈ allGridB := by
    simp only [allGridB, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact ⟨e5, ⟨he5, by omega⟩, e41, ⟨he41, by omega⟩, e43, ⟨he43, by omega⟩, e47, ⟨he47, by omega⟩, a1, ⟨ha1, by omega⟩, a2, ⟨ha2, by omega⟩, rfl⟩
  have hmem_live : (e5, e41, e43, e47, a1, a2) ∈ live := by
    rw [← hcov]
    exact List.mem_filter.mpr ⟨hmem_grid, decide_eq_true hnb⟩
  have hbox := List.all_eq_true.1 hall (e5, e41, e43, e47, a1, a2) hmem_live
  simp only [boxChkB, Bool.and_eq_true] at hbox
  exact hbox

theorem deep_noFail {u s q : ℕ} (hq99 : 83 ≤ q)
    (hinv : 19 * u ≤ 10 * s) (huq : u * q < NB) (hlarge : 45 * NB ≤ u * u) :
    u + 39 * q + 37 ≤ s := by
  by_contra hnot
  have hsle : s ≤ u + 39 * q + 36 := by omega
  have h9 : 9 * u ≤ 390 * q + 360 := by omega
  have h45q : 45 * q < u := by
    by_contra hle
    have h1 : u ≤ 45 * q := by omega
    have h2 : u * u ≤ 45 * (u * q) := by nlinarith
    have h3 : 45 * (u * q) < 45 * NB := Nat.mul_lt_mul_of_pos_left huq (by decide)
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
    (hD : D = 2 ∨ D = 7 ∨ D = 11 ∨ D = 22 ∨ D = 36) :
    okB M s = true := by
  have hsdvd : s ∣ sumDivs n := by
    rw [hsM, hn_eq, sumDivs_mul_coprime hcop]
    exact dvd_mul_right _ _
  have hMdvd : M ∣ n := by rw [hn_eq]; exact dvd_mul_right _ _
  have hD_dvd : D ∣ 9 * 308 := by
    rcases hD with rfl | rfl | rfl | rfl | rfl <;> decide
  have hg_dvd : Nat.gcd s M = 1 ∨ Nat.gcd s M = 3 ∨ Nat.gcd s M = 9 := by
    set g := Nat.gcd s M
    have hgs : g ∣ s := Nat.gcd_dvd_left s M
    have hgM : g ∣ M := Nat.gcd_dvd_right s M
    have hgsn : g ∣ sumDivs n := dvd_trans hgs hsdvd
    have hg2n : g ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans hgM hMdvd) 2
    have hgD : g ∣ D := (Nat.dvd_add_right hg2n).1 (by rw [← hsn]; exact hgsn)
    have hg_mul : g ∣ 9 * 308 := dvd_trans hgD hD_dvd
    have hg_cop : g.Coprime 308 := hM308.coprime_dvd_left hgM
    have hg9 : g ∣ 9 := hg_cop.dvd_of_dvd_mul_right hg_mul
    have hgle : g ≤ 9 := Nat.le_of_dvd (by decide) hg9
    interval_cases g <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact absurd hg9 (by decide)
  simp only [okB, fastGcd_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  rcases hg_dvd with h1 | h3 | h9
  · exact ⟨hdefM, Or.inl (Or.inl h1)⟩
  · exact ⟨hdefM, Or.inl (Or.inr h3)⟩
  · exact ⟨hdefM, Or.inr h9⟩


theorem not_dvd_base {e5 e41 e43 e47 q : ℕ} (hq : q.Prime) (hq48 : 48 ≤ q) :
    ¬ q ∣ (9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47) := by
  intro hd
  rcases hq.dvd_mul.1 hd with h1 | h47
  · rcases hq.dvd_mul.1 h1 with h2 | h43
    · rcases hq.dvd_mul.1 h2 with h3 | h41
      · rcases hq.dvd_mul.1 h3 with h9 | h5
        · exact absurd (le_trans hq48 (Nat.le_of_dvd (by decide) h9)) (by decide)
        · exact absurd (le_trans hq48 (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h5))) (by decide)
      · exact absurd (le_trans hq48 (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h41))) (by decide)
    · exact absurd (le_trans hq48 (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h43))) (by decide)
  · exact absurd (le_trans hq48 (Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h47))) (by decide)

theorem sumDivs_base {e5 e41 e43 e47 : ℕ} :
    sumDivs (uBase e5 e41 e43 e47) = sBase e5 e41 e43 e47 := by
  have hp5 : (5 : ℕ).Prime := by decide
  have hp41 : (41 : ℕ).Prime := by decide
  have hp43 : (43 : ℕ).Prime := by decide
  have hp47 : (47 : ℕ).Prime := by decide
  have hc9_5 : (9 : ℕ).Coprime (5 ^ e5) := Nat.Coprime.pow_right e5 (by decide)
  have hc_41 : (9 * 5 ^ e5).Coprime (41 ^ e41) :=
    Nat.Coprime.pow_right e41 ((by decide : (9 : ℕ).Coprime 41).mul_left (Nat.Coprime.pow_left e5 (by decide : (5 : ℕ).Coprime 41)))
  have hc_43 : (9 * 5 ^ e5 * 41 ^ e41).Coprime (43 ^ e43) :=
    Nat.Coprime.pow_right e43 (((by decide : (9 : ℕ).Coprime 43).mul_left (Nat.Coprime.pow_left e5 (by decide : (5 : ℕ).Coprime 43))).mul_left (Nat.Coprime.pow_left e41 (by decide : (41 : ℕ).Coprime 43)))
  have hc_47 : (9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43).Coprime (47 ^ e47) :=
    Nat.Coprime.pow_right e47 ((((by decide : (9 : ℕ).Coprime 47).mul_left (Nat.Coprime.pow_left e5 (by decide : (5 : ℕ).Coprime 47))).mul_left (Nat.Coprime.pow_left e41 (by decide : (41 : ℕ).Coprime 47))).mul_left (Nat.Coprime.pow_left e43 (by decide : (43 : ℕ).Coprime 47)))
  dsimp only [uBase, sBase]
  rw [sumDivs_mul_coprime hc_47, sumDivs_mul_coprime hc_43,
      sumDivs_mul_coprime hc_41, sumDivs_mul_coprime hc9_5]
  have h9 : sumDivs 9 = 13 := by decide
  rw [h9, sumDivs_prime_pow hp5 e5, sumDivs_prime_pow hp41 e41,
      sumDivs_prime_pow hp43 e43, sumDivs_prime_pow hp47 e47]

theorem inv_base {e5 e41 e43 e47 : ℕ}
    (he5 : 2 ≤ e5) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47) :
    19 * uBase e5 e41 e43 e47 ≤ 10 * sBase e5 e41 e43 e47 := by
  have h5 := inv_525 he5
  have h41 := inv_p_ge1 (by decide : 2 ≤ 41) he41
  have h43 := inv_p_ge1 (by decide : 2 ≤ 43) he43
  have h47 := inv_p_ge1 (by decide : 2 ≤ 47) he47
  have hprod : 19 * (9 * 25 * 41 * 43 * 47) ≤ 10 * (13 * 31 * 42 * 44 * 48) := by decide
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h43) h47
  dsimp only [uBase, sBase]
  have hleft : (19 * (9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47)) * (25 * 41 * 43 * 47) ≤
      (10 * (13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 47 e47)) * (25 * 41 * 43 * 47) := by
    calc (19 * (9 * 5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47)) * (25 * 41 * 43 * 47)
        = (19 * (9 * 25 * 41 * 43 * 47)) * (5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47) := by ring
      _ ≤ (10 * (13 * 31 * 42 * 44 * 48)) * (5 ^ e5 * 41 ^ e41 * 43 ^ e43 * 47 ^ e47) :=
        Nat.mul_le_mul_right _ hprod
      _ = (10 * 13) * ((31 * 5 ^ e5) * ((41 + 1) * 41 ^ e41) * ((43 + 1) * 43 ^ e43) * ((47 + 1) * 47 ^ e47)) := by ring
      _ ≤ (10 * 13) * ((25 * sigmaPE 5 e5) * (41 * sigmaPE 41 e41) * (43 * sigmaPE 43 e43) * (47 * sigmaPE 47 e47)) :=
        Nat.mul_le_mul_left _ hmul
      _ = (10 * (13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 47 e47)) * (25 * 41 * 43 * 47) := by ring
  exact Nat.le_of_mul_le_mul_right hleft (by decide)

theorem cop_308_base {e5 e41 e43 e47 : ℕ} : (uBase e5 e41 e43 e47).Coprime 308 := by
  have hc9 : (9 : ℕ).Coprime 308 := by decide
  have hc5 : (5 ^ e5).Coprime 308 := Nat.Coprime.pow_left e5 (by decide)
  have hc41 : (41 ^ e41).Coprime 308 := Nat.Coprime.pow_left e41 (by decide)
  have hc43 : (43 ^ e43).Coprime 308 := Nat.Coprime.pow_left e43 (by decide)
  have hc47 : (47 ^ e47).Coprime 308 := Nat.Coprime.pow_left e47 (by decide)
  exact (((hc9.mul_left hc5).mul_left hc41).mul_left hc43).mul_left hc47

theorem solve_rem4 {q1 q0 e5 e41 e43 e47 a1 q2 a2 q3 a3 q4 a4 q5 a5 : ℕ}
    (hq1_pr : q1.Prime) (hq1_79 : 79 ≤ q1) (hq1_97 : q1 ≤ 97) (hq1_cop : q1.Coprime 308)
    (hq0_83 : 83 ≤ q0) (hq0_odd : q0 % 2 = 1) (hq0_q2 : q0 ≤ q2)
    (he5 : 2 ≤ e5) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47) (_ha1 : 1 ≤ a1)
    (hq2_le : q1 + 2 ≤ q2) (hq2_pr : q2.Prime) (hq2_odd : Odd q2) (ha2 : 1 ≤ a2)
    (hq3_le : q2 + 2 ≤ q3) (hq3_pr : q3.Prime) (hq3_odd : Odd q3) (ha3 : 1 ≤ a3)
    (hq4_le : q3 + 2 ≤ q4) (hq4_pr : q4.Prime) (hq4_odd : Odd q4) (ha4 : 1 ≤ a4)
    (hq5_le : q4 + 2 ≤ q5) (hq5_pr : q5.Prime) (hq5_odd : Odd q5) (ha5 : 1 ≤ a5)
    (hlt : uBase e5 e41 e43 e47 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 < NB)
    (hw : (uBase e5 e41 e43 e47 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5).Weird)
    (hdef : ∀ d ∈ (uBase e5 e41 e43 e47 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5).properDivisors, d.Deficient)
    (hchecks : chk4 (uBase e5 e41 e43 e47 * q1 ^ a1) (sBase e5 e41 e43 e47 * sigmaPE q1 a1) q0 = true ∧
      (if okL (uBase e5 e41 e43 e47 * q1 ^ a1) then
        lchk4 (uBase e5 e41 e43 e47 * q1 ^ a1) (sBase e5 e41 e43 e47 * sigmaPE q1 a1) q0
       else true) = true) : False := by
  set ub := uBase e5 e41 e43 e47
  set u0 : ℕ := ub * q1 ^ a1
  set u1 : ℕ := u0 * q2 ^ a2
  set u2 : ℕ := u1 * q3 ^ a3
  set u3 : ℕ := u2 * q4 ^ a4
  set n : ℕ := u3 * q5 ^ a5
  have hn_eq : n = u0 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by dsimp [n, u3, u2, u1]
  have hub_pos : 0 < ub := by dsimp [ub, uBase]; positivity
  have hu0_pos : 0 < u0 := Nat.mul_pos hub_pos (pow_pos hq1_pr.pos a1)
  have hu1_pos : 0 < u1 := Nat.mul_pos hu0_pos (pow_pos hq2_pr.pos a2)
  have hu2_pos : 0 < u2 := Nat.mul_pos hu1_pos (pow_pos hq3_pr.pos a3)
  have hu3_pos : 0 < u3 := Nat.mul_pos hu2_pos (pow_pos hq4_pr.pos a4)
  have hn_pos : 0 < n := Nat.mul_pos hu3_pos (pow_pos hq5_pr.pos a5)
  have hq2_83 : 83 ≤ q2 := le_trans hq0_83 hq0_q2
  have hq3_83 : 83 ≤ q3 := le_trans hq2_83 (le_trans (Nat.le_add_right q2 2) hq3_le)
  have hq4_83 : 83 ≤ q4 := le_trans hq3_83 (le_trans (Nat.le_add_right q3 2) hq4_le)
  have hq5_83 : 83 ≤ q5 := le_trans hq4_83 (le_trans (Nat.le_add_right q4 2) hq5_le)
  have hq1_nd : ¬ q1 ∣ ub := not_dvd_base hq1_pr (by omega)
  have hcop_q_u0 : ∀ {q : ℕ}, q.Prime → q1 + 2 ≤ q → ¬ q ∣ u0 := by
    intro q hq hle hd
    rcases hq.dvd_mul.1 hd with hubd | hq1d
    · exact not_dvd_base hq (by omega) hubd
    · rcases hq1_pr.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hq1d) with h1 | hqeq
      · exact hq.ne_one h1
      · omega
  have hq2_nd : ¬ q2 ∣ u0 := hcop_q_u0 hq2_pr hq2_le
  have hq3_nd : ¬ q3 ∣ u1 := by
    intro hd
    rcases hq3_pr.dvd_mul.1 hd with hu0d | hq2d
    · exact hcop_q_u0 hq3_pr (le_trans hq2_le (le_trans (Nat.le_add_right q2 2) hq3_le)) hu0d
    · rcases hq2_pr.eq_one_or_self_of_dvd q3 (hq3_pr.dvd_of_dvd_pow hq2d) with h1 | hqeq
      · exact hq3_pr.ne_one h1
      · omega
  have hq4_nd : ¬ q4 ∣ u2 := by
    intro hd
    rcases hq4_pr.dvd_mul.1 hd with hu1d | hq3d
    · rcases hq4_pr.dvd_mul.1 hu1d with hu0d | hq2d
      · exact hcop_q_u0 hq4_pr (le_trans hq2_le (le_trans (Nat.le_add_right q2 2) (le_trans hq3_le (le_trans (Nat.le_add_right q3 2) hq4_le)))) hu0d
      · rcases hq2_pr.eq_one_or_self_of_dvd q4 (hq4_pr.dvd_of_dvd_pow hq2d) with h1 | hqeq
        · exact hq4_pr.ne_one h1
        · omega
    · rcases hq3_pr.eq_one_or_self_of_dvd q4 (hq4_pr.dvd_of_dvd_pow hq3d) with h1 | hqeq
      · exact hq4_pr.ne_one h1
      · omega
  have hq5_nd : ¬ q5 ∣ u3 := by
    intro hd
    rcases hq5_pr.dvd_mul.1 hd with hu2d | hq4d
    · rcases hq5_pr.dvd_mul.1 hu2d with hu1d | hq3d
      · rcases hq5_pr.dvd_mul.1 hu1d with hu0d | hq2d
        · exact hcop_q_u0 hq5_pr (le_trans hq2_le (le_trans (Nat.le_add_right q2 2) (le_trans hq3_le (le_trans (Nat.le_add_right q3 2) (le_trans hq4_le (le_trans (Nat.le_add_right q4 2) hq5_le)))))) hu0d
        · rcases hq2_pr.eq_one_or_self_of_dvd q5 (hq5_pr.dvd_of_dvd_pow hq2d) with h1 | hqeq
          · exact hq5_pr.ne_one h1
          · omega
      · rcases hq3_pr.eq_one_or_self_of_dvd q5 (hq5_pr.dvd_of_dvd_pow hq3d) with h1 | hqeq
        · exact hq5_pr.ne_one h1
        · omega
    · rcases hq4_pr.eq_one_or_self_of_dvd q5 (hq5_pr.dvd_of_dvd_pow hq4d) with h1 | hqeq
      · exact hq5_pr.ne_one h1
      · omega
  have hsub_eq : sumDivs ub = sBase e5 e41 e43 e47 := sumDivs_base
  have hs0_eq : sumDivs u0 = sBase e5 e41 e43 e47 * sigmaPE q1 a1 := by
    rw [← hsub_eq]; exact sumDivs_mul_prime_pow hq1_pr hq1_nd
  set s0 : ℕ := sumDivs u0
  set s1 : ℕ := sumDivs u1
  set s2 : ℕ := sumDivs u2
  set s3 : ℕ := sumDivs u3
  have hs1_eq : s1 = s0 * sigmaPE q2 a2 := sumDivs_mul_prime_pow hq2_pr hq2_nd
  have hs2_eq : s2 = s1 * sigmaPE q3 a3 := sumDivs_mul_prime_pow hq3_pr hq3_nd
  have hs3_eq : s3 = s2 * sigmaPE q4 a4 := sumDivs_mul_prime_pow hq4_pr hq4_nd
  have hsn_eq : sumDivs n = s3 * sigmaPE q5 a5 := sumDivs_mul_prime_pow hq5_pr hq5_nd
  have hinv0 : 19 * u0 ≤ 10 * s0 := by
    rw [hs0_eq]
    have hinv_b := inv_base he5 he41 he43 he47
    calc 19 * (ub * q1 ^ a1) = (19 * ub) * q1 ^ a1 := by ring
      _ ≤ (10 * sBase e5 e41 e43 e47) * sigmaPE q1 a1 := Nat.mul_le_mul hinv_b (pow_le_sigmaPE q1 a1)
      _ = 10 * (sBase e5 e41 e43 e47 * sigmaPE q1 a1) := by ring
  have hinv1 : 19 * u1 ≤ 10 * s1 := by
    rw [hs1_eq]; calc 19 * (u0 * q2 ^ a2) = (19 * u0) * q2 ^ a2 := by ring
      _ ≤ (10 * s0) * sigmaPE q2 a2 := Nat.mul_le_mul hinv0 (pow_le_sigmaPE q2 a2)
      _ = 10 * (s0 * sigmaPE q2 a2) := by ring
  have hinv2 : 19 * u2 ≤ 10 * s2 := by
    rw [hs2_eq]; calc 19 * (u1 * q3 ^ a3) = (19 * u1) * q3 ^ a3 := by ring
      _ ≤ (10 * s1) * sigmaPE q3 a3 := Nat.mul_le_mul hinv1 (pow_le_sigmaPE q3 a3)
      _ = 10 * (s1 * sigmaPE q3 a3) := by ring
  have hinv3 : 19 * u3 ≤ 10 * s3 := by
    rw [hs3_eq]; calc 19 * (u2 * q4 ^ a4) = (19 * u2) * q4 ^ a4 := by ring
      _ ≤ (10 * s2) * sigmaPE q4 a4 := Nat.mul_le_mul hinv2 (pow_le_sigmaPE q4 a4)
      _ = 10 * (s2 * sigmaPE q4 a4) := by ring
  have hdef0 : s0 < 2 * u0 := by
    have hmem : u0 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact ⟨q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5, by ring⟩
      · have h2 : 83 ≤ q2 ^ a2 := le_trans hq2_83 (Nat.le_self_pow (by omega) q2)
        have h25 : 83 ≤ q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 :=
          le_trans (le_trans (le_trans h2 (Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3)))
            (Nat.le_mul_of_pos_right _ (pow_pos hq4_pr.pos a4)))
            (Nat.le_mul_of_pos_right _ (pow_pos hq5_pr.pos a5))
        rw [hn_eq]
        calc u0 = u0 * 1 := (mul_one u0).symm
          _ < u0 * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := Nat.mul_lt_mul_of_pos_left (by omega) hu0_pos
          _ = u0 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by ring
    have hd := hdef u0 hmem; change sumProp u0 < u0 at hd
    dsimp only [s0]; rw [sumDivs_eq_sumProp_add u0]; omega
  have hdef1 : s1 < 2 * u1 := by
    have hmem : u1 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨?_, ?_⟩
      · exact ⟨q3 ^ a3 * q4 ^ a4 * q5 ^ a5, by dsimp [n, u3, u2]; ring⟩
      · have h3 : 83 ≤ q3 ^ a3 := le_trans hq3_83 (Nat.le_self_pow (by omega) q3)
        have h35 : 83 ≤ q3 ^ a3 * q4 ^ a4 * q5 ^ a5 :=
          le_trans (le_trans h3 (Nat.le_mul_of_pos_right _ (pow_pos hq4_pr.pos a4)))
            (Nat.le_mul_of_pos_right _ (pow_pos hq5_pr.pos a5))
        calc u1 = u1 * 1 := (mul_one u1).symm
          _ < u1 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := Nat.mul_lt_mul_of_pos_left (by omega) hu1_pos
          _ = n := by dsimp [n, u3, u2]; ring
    have hd := hdef u1 hmem; change sumProp u1 < u1 at hd
    dsimp only [s1]; rw [sumDivs_eq_sumProp_add u1]; omega
  have hdef2 : s2 < 2 * u2 := by
    have hmem : u2 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨?_, ?_⟩
      · exact ⟨q4 ^ a4 * q5 ^ a5, by dsimp [n, u3]; ring⟩
      · have h4 : 83 ≤ q4 ^ a4 := le_trans hq4_83 (Nat.le_self_pow (by omega) q4)
        have h45 : 83 ≤ q4 ^ a4 * q5 ^ a5 := le_trans h4 (Nat.le_mul_of_pos_right _ (pow_pos hq5_pr.pos a5))
        calc u2 = u2 * 1 := (mul_one u2).symm
          _ < u2 * (q4 ^ a4 * q5 ^ a5) := Nat.mul_lt_mul_of_pos_left (by omega) hu2_pos
          _ = n := by dsimp [n, u3]; ring
    have hd := hdef u2 hmem; change sumProp u2 < u2 at hd
    dsimp only [s2]; rw [sumDivs_eq_sumProp_add u2]; omega
  have hdef3 : s3 < 2 * u3 := by
    have hmem : u3 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨dvd_mul_right u3 _, ?_⟩
      · have h5 : 83 ≤ q5 ^ a5 := le_trans hq5_83 (Nat.le_self_pow (by omega) q5)
        calc u3 = u3 * 1 := (mul_one u3).symm
          _ < u3 * q5 ^ a5 := Nat.mul_lt_mul_of_pos_left (by omega) hu3_pos
    have hd := hdef u3 hmem; change sumProp u3 < u3 at hd
    dsimp only [s3]; rw [sumDivs_eq_sumProp_add u3]; omega
  have hchk4 : chk4 u0 s0 q0 = true := by simpa only [u0, ub, s0, hs0_eq] using hchecks.1
  have hlchk4_if : (if okL u0 then lchk4 u0 s0 q0 else true) = true := by
    have h2 := hchecks.2; rw [← hs0_eq] at h2; exact h2
  set D : ℕ := sumProp n - n
  have hab_n : 2 * n < sumDivs n := by
    rw [sumDivs_eq_sumProp_add n]; have := hw.1; change n < sumProp n at this; omega
  have hD_eq : sumDivs n = 2 * n + D := by
    have hle : n ≤ sumProp n := le_of_lt hw.1
    rw [sumDivs_eq_sumProp_add n]; dsimp only [D]; omega
  have h3_b : 3 ∣ ub := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _
  have h3_0 : 3 ∣ u0 := dvd_mul_of_dvd_left h3_b _
  have h3_1 : 3 ∣ u1 := dvd_mul_of_dvd_left h3_0 _
  have h3_2 : 3 ∣ u2 := dvd_mul_of_dvd_left h3_1 _
  have h3_3 : 3 ∣ u3 := dvd_mul_of_dvd_left h3_2 _
  have hy4 : ysPred [(q2, a2), (q3, a3), (q4, a4), (q5, a5)] q2 :=
    ⟨le_rfl, by omega, hq2_pr, hq2_odd, ha2, ⟨hq3_le, by omega, hq3_pr, hq3_odd, ha3, ⟨hq4_le, by omega, hq4_pr, hq4_odd, ha4, ⟨hq5_le, by omega, hq5_pr, hq5_odd, ha5, trivial⟩⟩⟩⟩
  have hy3 : ysPred [(q3, a3), (q4, a4), (q5, a5)] q3 :=
    ⟨le_rfl, by omega, hq3_pr, hq3_odd, ha3, ⟨hq4_le, by omega, hq4_pr, hq4_odd, ha4, ⟨hq5_le, by omega, hq5_pr, hq5_odd, ha5, trivial⟩⟩⟩
  have hy2 : ysPred [(q4, a4), (q5, a5)] q4 :=
    ⟨le_rfl, by omega, hq4_pr, hq4_odd, ha4, ⟨hq5_le, by omega, hq5_pr, hq5_odd, ha5, trivial⟩⟩
  have hokrem4 : okRem u0 s0 q2 4 = true := by
    have hp_eq : prodP [(q2, a2), (q3, a3), (q4, a4), (q5, a5)] = q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by simp [prodP]; ring
    have hs_eq : prodS [(q2, a2), (q3, a3), (q4, a4), (q5, a5)] = sigmaPE q2 a2 * sigmaPE q3 a3 * sigmaPE q4 a4 * sigmaPE q5 a5 := by simp [prodS]; ring
    have hab4 : 2 * (u0 * prodP [(q2, a2), (q3, a3), (q4, a4), (q5, a5)]) < s0 * prodS [(q2, a2), (q3, a3), (q4, a4), (q5, a5)] := by
      have heq0 : u0 * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) = n := by rw [hn_eq]; ring
      rw [hp_eq, hs_eq, heq0]; rw [hsn_eq, hs3_eq, hs2_eq, hs1_eq] at hab_n; convert hab_n using 1; ring
    exact okRem_of_abundant (by omega) hy4 hab4
  have hokrem3 : okRem u1 s1 q3 3 = true := by
    have hp_eq : prodP [(q3, a3), (q4, a4), (q5, a5)] = q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by simp [prodP]; ring
    have hs_eq : prodS [(q3, a3), (q4, a4), (q5, a5)] = sigmaPE q3 a3 * sigmaPE q4 a4 * sigmaPE q5 a5 := by simp [prodS]; ring
    have hab3 : 2 * (u1 * prodP [(q3, a3), (q4, a4), (q5, a5)]) < s1 * prodS [(q3, a3), (q4, a4), (q5, a5)] := by
      rw [hp_eq, hs_eq]; rw [hsn_eq, hs3_eq, hs2_eq] at hab_n
      have heq1 : u1 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5) = n := by dsimp [n, u3, u2]; ring
      rw [heq1]; convert hab_n using 1; ring
    exact okRem_of_abundant (by omega) hy3 hab3
  have hokrem2 : okRem u2 s2 q4 2 = true := by
    have hp_eq : prodP [(q4, a4), (q5, a5)] = q4 ^ a4 * q5 ^ a5 := by simp [prodP]
    have hs_eq : prodS [(q4, a4), (q5, a5)] = sigmaPE q4 a4 * sigmaPE q5 a5 := by simp [prodS]
    have hab2 : 2 * (u2 * prodP [(q4, a4), (q5, a5)]) < s2 * prodS [(q4, a4), (q5, a5)] := by
      rw [hp_eq, hs_eq]; rw [hsn_eq, hs3_eq] at hab_n
      have heq2 : u2 * (q4 ^ a4 * q5 ^ a5) = n := by dsimp [n, u3]; ring
      rw [heq2]; convert hab_n using 1; ring
    exact okRem_of_abundant (by omega) hy2 hab2
  have hu0_q2_4 : u0 * q2 ^ 4 < NB := by
    have h2 : q2 ≤ q2 ^ a2 := Nat.le_self_pow (by omega) q2
    have h3 : q2 ≤ q3 ^ a3 := le_trans (le_trans (Nat.le_add_right q2 2) hq3_le) (Nat.le_self_pow (by omega) q3)
    have h4 : q2 ≤ q4 ^ a4 := le_trans (le_trans (Nat.le_add_right q2 2) (le_trans hq3_le (le_trans (Nat.le_add_right q3 2) hq4_le))) (Nat.le_self_pow (by omega) q4)
    have h5 : q2 ≤ q5 ^ a5 := le_trans (le_trans (Nat.le_add_right q2 2) (le_trans hq3_le (le_trans (Nat.le_add_right q3 2) (le_trans hq4_le (le_trans (Nat.le_add_right q4 2) hq5_le))))) (Nat.le_self_pow (by omega) q5)
    have : u0 * q2 ^ 4 ≤ n := by
      rw [hn_eq]; calc u0 * q2 ^ 4 = u0 * q2 * q2 * q2 * q2 := by ring
        _ ≤ u0 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u0 h2) h3) h4) h5
    exact lt_of_le_of_lt this hlt
  have hu0_a2_q23 : u0 * q2 ^ a2 * (q2 + 2) ^ 3 < NB := by
    have h3 : q2 + 2 ≤ q3 ^ a3 := le_trans hq3_le (Nat.le_self_pow (by omega) q3)
    have h4 : q2 + 2 ≤ q4 ^ a4 := le_trans hq3_le (le_trans (Nat.le_add_right q3 2) (le_trans hq4_le (Nat.le_self_pow (by omega) q4)))
    have h5 : q2 + 2 ≤ q5 ^ a5 := le_trans hq3_le (le_trans (Nat.le_add_right q3 2) (le_trans hq4_le (le_trans (Nat.le_add_right q4 2) (le_trans hq5_le (Nat.le_self_pow (by omega) q5)))))
    have : u0 * q2 ^ a2 * (q2 + 2) ^ 3 ≤ n := by
      rw [hn_eq]; calc u0 * q2 ^ a2 * (q2 + 2) ^ 3 = (u0 * q2 ^ a2) * (q2 + 2) * (q2 + 2) * (q2 + 2) := by ring
        _ ≤ (u0 * q2 ^ a2) * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) h5
    exact lt_of_le_of_lt this hlt
  have hu1_q3_3 : u1 * q3 ^ 3 < NB := by
    have h3 : q3 ≤ q3 ^ a3 := Nat.le_self_pow (by omega) q3
    have h4 : q3 ≤ q4 ^ a4 := le_trans (le_trans (Nat.le_add_right q3 2) hq4_le) (Nat.le_self_pow (by omega) q4)
    have h5 : q3 ≤ q5 ^ a5 := le_trans (le_trans (Nat.le_add_right q3 2) (le_trans hq4_le (le_trans (Nat.le_add_right q4 2) hq5_le))) (Nat.le_self_pow (by omega) q5)
    have : u1 * q3 ^ 3 ≤ n := by
      dsimp [n, u3, u2]; calc u1 * q3 ^ 3 = u1 * q3 * q3 * q3 := by ring
        _ ≤ u1 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u1 h3) h4) h5
    exact lt_of_le_of_lt this hlt
  have hu1_a3_q32 : u1 * q3 ^ a3 * (q3 + 2) ^ 2 < NB := by
    have h4 : q3 + 2 ≤ q4 ^ a4 := le_trans hq4_le (Nat.le_self_pow (by omega) q4)
    have h5 : q3 + 2 ≤ q5 ^ a5 := le_trans hq4_le (le_trans (Nat.le_add_right q4 2) (le_trans hq5_le (Nat.le_self_pow (by omega) q5)))
    have : u1 * q3 ^ a3 * (q3 + 2) ^ 2 ≤ n := by
      dsimp [n, u3, u2]; calc u1 * q3 ^ a3 * (q3 + 2) ^ 2 = (u1 * q3 ^ a3) * (q3 + 2) * (q3 + 2) := by ring
        _ ≤ (u1 * q3 ^ a3) * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) h5
    exact lt_of_le_of_lt this hlt
  have hu2_q4_2 : u2 * q4 ^ 2 < NB := by
    have h4 : q4 ≤ q4 ^ a4 := Nat.le_self_pow (by omega) q4
    have h5 : q4 ≤ q5 ^ a5 := le_trans (le_trans (Nat.le_add_right q4 2) hq5_le) (Nat.le_self_pow (by omega) q5)
    have : u2 * q4 ^ 2 ≤ n := by
      dsimp [n, u3]; calc u2 * q4 ^ 2 = u2 * q4 * q4 := by ring
        _ ≤ u2 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul_left u2 h4) h5
    exact lt_of_le_of_lt this hlt
  have hu2_a4_q41 : u2 * q4 ^ a4 * (q4 + 2) ^ 1 < NB := by
    have h5 : q4 + 2 ≤ q5 ^ a5 := le_trans hq5_le (Nat.le_self_pow (by omega) q5)
    have : u2 * q4 ^ a4 * (q4 + 2) ^ 1 ≤ n := by
      rw [pow_one]; dsimp [n, u3]; exact Nat.mul_le_mul_left _ h5
    exact lt_of_le_of_lt this hlt
  have hu3_q5 : u3 * q5 < NB := by
    have h5 : q5 ≤ q5 ^ a5 := Nat.le_self_pow (by omega) q5
    have : u3 * q5 ≤ n := by dsimp [n]; exact Nat.mul_le_mul_left u3 h5
    exact lt_of_le_of_lt this hlt
  by_cases h37 : 37 ≤ D
  · have hcov_b : Cov ub := cov_slot_base he5 he41 he43 he47
    have hsp_b : 7701 ≤ sumProp ub := sumProp_base_ge he5 he41 he43 he47
    have hcov0 : Cov u0 := cov_qlift hq1_pr (by omega) hq1_nd h3_b hub_pos hcov_b (by omega) a1
    have hnoFail0 : u0 + 39 * q2 + 37 ≤ s0 := by
      by_cases hok0 : okL u0 = true
      · simp only [hok0, ↓reduceIte, lchk4, hdef0, Bool.and_eq_true] at hlchk4_if
        exact nodeOK_sound hlchk4_if.1 hq0_q2 (by omega) (by omega) hu0_q2_4 hokrem4
      · simp only [okL, decide_eq_true_eq, not_lt] at hok0
        have hu0q2 : u0 * q2 < NB := by
          have h2 : q2 ≤ q2 ^ a2 := Nat.le_self_pow (by omega) q2
          have h3 : 1 ≤ q3 ^ a3 := Nat.one_le_pow a3 q3 hq3_pr.pos
          have h4 : 1 ≤ q4 ^ a4 := Nat.one_le_pow a4 q4 hq4_pr.pos
          have h5 : 1 ≤ q5 ^ a5 := Nat.one_le_pow a5 q5 hq5_pr.pos
          have : u0 * q2 ≤ n := by
            rw [hn_eq]; calc u0 * q2 = u0 * q2 * 1 * 1 * 1 := by ring
              _ ≤ u0 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u0 h2) h3) h4) h5
          exact lt_of_le_of_lt this hlt
        exact deep_noFail hq2_83 hinv0 hu0q2 hok0
    have hbig0 : 39 * q2 + 37 ≤ sumProp u0 := by
      have : (39 * q2 + 37) + u0 ≤ sumProp u0 + u0 := by rw [← sumDivs_eq_sumProp_add u0]; omega
      exact Nat.le_of_add_le_add_right this
    have hcov1 : Cov u1 := cov_qlift hq2_pr (by omega) hq2_nd h3_0 hu0_pos hcov0 hbig0 a2
    have hlchk3_if : (if okL u1 then lchk3 u1 s1 (q2 + 2) else true) = true := by
      by_cases hok0 : okL u0 = true
      · simp only [hok0, ↓reduceIte, lchk4, hdef0, Bool.and_eq_true] at hlchk4_if
        have hqloop := qLoopL_sound
          (fun u s qlo => if okL u then lchk3 u s qlo else true)
          (fun u s qlo => (if okL u then lchk3 u s qlo else true) = true)
          (fun _ _ _ h => h) (fun _ _ _ h => by simp [h])
          15 3 u0 s0 q0 q2 a2 hlchk4_if.2 hq0_83 hq0_q2
          (by rw [Nat.odd_iff.1 hq2_odd, hq0_odd]) hq2_pr ha2 hu0_q2_4 hokrem4 hu0_a2_q23
        simpa [u1, hs1_eq] using hqloop
      · simp only [okL, decide_eq_true_eq, not_lt] at hok0
        have hok1_f : okL u1 = false := by
          simp only [okL, decide_eq_false_iff_not, not_lt]
          have : u0 ≤ u1 := Nat.le_mul_of_pos_right u0 (pow_pos hq2_pr.pos a2)
          exact le_trans hok0 (Nat.mul_le_mul this this)
        simp [hok1_f]
    have hnoFail1 : u1 + 39 * q3 + 37 ≤ s1 := by
      by_cases hok1 : okL u1 = true
      · simp only [hok1, ↓reduceIte, lchk3, hdef1, Bool.and_eq_true] at hlchk3_if
        exact nodeOK_sound hlchk3_if.1 hq3_le (by omega) (by omega) hu1_q3_3 hokrem3
      · simp only [okL, decide_eq_true_eq, not_lt] at hok1
        have hu1q3 : u1 * q3 < NB := by
          have h3 : q3 ≤ q3 ^ a3 := Nat.le_self_pow (by omega) q3
          have h4 : 1 ≤ q4 ^ a4 := Nat.one_le_pow a4 q4 hq4_pr.pos
          have h5 : 1 ≤ q5 ^ a5 := Nat.one_le_pow a5 q5 hq5_pr.pos
          have : u1 * q3 ≤ n := by
            dsimp [n, u3, u2]; calc u1 * q3 = u1 * q3 * 1 * 1 := by ring
              _ ≤ u1 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u1 h3) h4) h5
          exact lt_of_le_of_lt this hlt
        exact deep_noFail hq3_83 hinv1 hu1q3 hok1
    have hbig1 : 39 * q3 + 37 ≤ sumProp u1 := by
      have : (39 * q3 + 37) + u1 ≤ sumProp u1 + u1 := by rw [← sumDivs_eq_sumProp_add u1]; omega
      exact Nat.le_of_add_le_add_right this
    have hcov2 : Cov u2 := cov_qlift hq3_pr (by omega) hq3_nd h3_1 hu1_pos hcov1 hbig1 a3
    have hlchk2_if : (if okL u2 then lchk2 u2 s2 (q3 + 2) else true) = true := by
      by_cases hok1 : okL u1 = true
      · simp only [hok1, ↓reduceIte, lchk3, hdef1, Bool.and_eq_true] at hlchk3_if
        have hqloop := qLoopL_sound
          (fun u s qlo => if okL u then lchk2 u s qlo else true)
          (fun u s qlo => (if okL u then lchk2 u s qlo else true) = true)
          (fun _ _ _ h => h) (fun _ _ _ h => by simp [h])
          20 2 u1 s1 (q2 + 2) q3 a3 hlchk3_if.2 (by omega) hq3_le
          (by rw [Nat.odd_iff.1 hq3_odd, Nat.add_mod_right q2 2, Nat.odd_iff.1 hq2_odd]) hq3_pr ha3 hu1_q3_3 hokrem3 hu1_a3_q32
        simpa [u2, hs2_eq] using hqloop
      · simp only [okL, decide_eq_true_eq, not_lt] at hok1
        have hok2_f : okL u2 = false := by
          simp only [okL, decide_eq_false_iff_not, not_lt]
          have : u1 ≤ u2 := Nat.le_mul_of_pos_right u1 (pow_pos hq3_pr.pos a3)
          exact le_trans hok1 (Nat.mul_le_mul this this)
        simp [hok2_f]
    have hnoFail2 : u2 + 39 * q4 + 37 ≤ s2 := by
      by_cases hok2 : okL u2 = true
      · simp only [hok2, ↓reduceIte, lchk2, hdef2, Bool.and_eq_true] at hlchk2_if
        exact nodeOK_sound hlchk2_if.1 hq4_le (by omega) (by omega) hu2_q4_2 hokrem2
      · simp only [okL, decide_eq_true_eq, not_lt] at hok2
        have hu2q4 : u2 * q4 < NB := by
          have h4 : q4 ≤ q4 ^ a4 := Nat.le_self_pow (by omega) q4
          have h5 : 1 ≤ q5 ^ a5 := Nat.one_le_pow a5 q5 hq5_pr.pos
          have : u2 * q4 ≤ n := by
            dsimp [n, u3]; calc u2 * q4 = u2 * q4 * 1 := by ring
              _ ≤ u2 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul_left u2 h4) h5
          exact lt_of_le_of_lt this hlt
        exact deep_noFail hq4_83 hinv2 hu2q4 hok2
    have hbig2 : 39 * q4 + 37 ≤ sumProp u2 := by
      have : (39 * q4 + 37) + u2 ≤ sumProp u2 + u2 := by rw [← sumDivs_eq_sumProp_add u2]; omega
      exact Nat.le_of_add_le_add_right this
    have hcov3 : Cov u3 := cov_qlift hq4_pr (by omega) hq4_nd h3_2 hu2_pos hcov2 hbig2 a4
    have hlchk1_if : (if okL u3 then lchk1 u3 s3 (q4 + 2) else true) = true := by
      by_cases hok2 : okL u2 = true
      · simp only [hok2, ↓reduceIte, lchk2, hdef2, Bool.and_eq_true] at hlchk2_if
        have hqloop := qLoopL_sound
          (fun u s qlo => if okL u then lchk1 u s qlo else true)
          (fun u s qlo => (if okL u then lchk1 u s qlo else true) = true)
          (fun _ _ _ h => h) (fun _ _ _ h => by simp [h])
          50 1 u2 s2 (q3 + 2) q4 a4 hlchk2_if.2 (by omega) hq4_le
          (by rw [Nat.odd_iff.1 hq4_odd, Nat.add_mod_right q3 2, Nat.odd_iff.1 hq3_odd]) hq4_pr ha4 hu2_q4_2 hokrem2 hu2_a4_q41
        simpa [u3, hs3_eq] using hqloop
      · simp only [okL, decide_eq_true_eq, not_lt] at hok2
        have hok3_f : okL u3 = false := by
          simp only [okL, decide_eq_false_iff_not, not_lt]
          have : u2 ≤ u3 := Nat.le_mul_of_pos_right u2 (pow_pos hq4_pr.pos a4)
          exact le_trans hok2 (Nat.mul_le_mul this this)
        simp [hok3_f]
    have hnoFail3 : u3 + 39 * q5 + 37 ≤ s3 := by
      by_cases hok3 : okL u3 = true
      · simp only [hok3, ↓reduceIte, lchk1, hdef3, ↓reduceIte] at hlchk1_if
        have hrem1 : okRem u3 s3 q5 1 = true := by
          simp only [okRem, remDen, remNum, mul_one, decide_eq_true_eq]
          have hmul_sig : (q5 - 1) * sigmaPE q5 a5 < q5 * q5 ^ a5 := by
            have hsig := mul_sub_sigmaPE q5 a5 (by omega); rw [pow_succ'] at hsig; omega
          have hmul : (2 * u3 * (q5 - 1)) * q5 ^ a5 < (s3 * q5) * q5 ^ a5 := by
            calc (2 * u3 * (q5 - 1)) * q5 ^ a5 = 2 * (u3 * q5 ^ a5) * (q5 - 1) := by ring
              _ < sumDivs n * (q5 - 1) := Nat.mul_lt_mul_of_pos_right hab_n (by omega)
              _ = s3 * ((q5 - 1) * sigmaPE q5 a5) := by rw [hsn_eq]; ring
              _ < s3 * (q5 * q5 ^ a5) := by
                have hs3_pos : 0 < s3 := by
                  refine Nat.pos_of_ne_zero (fun hs0 => ?_)
                  have := lt_of_le_of_lt (Nat.zero_le _) hab_n
                  rw [hsn_eq, hs0, zero_mul] at this; exact Nat.lt_irrefl 0 this
                exact Nat.mul_lt_mul_of_pos_left hmul_sig hs3_pos
              _ = (s3 * q5) * q5 ^ a5 := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        exact nodeOK_sound hlchk1_if hq5_le (by omega) (by omega) (by simpa only [pow_one] using hu3_q5) hrem1
      · simp only [okL, decide_eq_true_eq, not_lt] at hok3
        exact deep_noFail hq5_83 hinv3 hu3_q5 hok3
    have hbig3 : 39 * q5 + 37 ≤ sumProp u3 := by
      have : (39 * q5 + 37) + u3 ≤ sumProp u3 + u3 := by rw [← sumDivs_eq_sumProp_add u3]; omega
      exact Nat.le_of_add_le_add_right this
    have hcovn : Cov n := cov_qlift hq5_pr (by omega) hq5_nd h3_3 hu3_pos hcov3 hbig3 a5
    have hu0_37 : 37 ≤ u0 := by
      have hp5 : 25 ≤ 5 ^ e5 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he5)
      have h95 : 37 ≤ 9 * 5 ^ e5 := by omega
      dsimp only [u0, ub, uBase]
      exact le_trans h95 (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e41))
        (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e43))
          (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e47))
            (Nat.le_mul_of_pos_right _ (pow_pos hq1_pr.pos a1)))))
    have hu0_le_n : u0 ≤ n := by
      rw [hn_eq]
      exact le_trans (Nat.le_mul_of_pos_right u0 (pow_pos hq2_pr.pos a2))
        (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3))
          (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq4_pr.pos a4))
            (Nat.le_mul_of_pos_right _ (pow_pos hq5_pr.pos a5))))
    exact not_weird_of_cov (le_trans hu0_37 hu0_le_n) hcovn hw h37
  · have hD_lt37 : D < 37 := lt_of_not_ge h37
    have hD_pos : 0 < D := Nat.sub_pos_of_lt hw.1
    have hD_cases : D = 2 ∨ D = 7 ∨ D = 11 ∨ D = 22 ∨ D = 36 := by
      by_contra hnot
      have hne2 : D ≠ 2 := fun h => hnot (Or.inl h)
      have hne7 : D ≠ 7 := fun h => hnot (Or.inr (Or.inl h))
      have hne11 : D ≠ 11 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hne22 : D ≠ 22 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hne36 : D ≠ 36 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      obtain ⟨T, hTsub, hTsum⟩ := small_cov_9225 hD_pos hD_lt37 hne2 hne7 hne11 hne22 hne36
      have h9225_dvd : 9225 ∣ n := by
        have he5_eq : e5 = 2 + (e5 - 2) := by omega
        have he41_eq : e41 = 1 + (e41 - 1) := by omega
        have : 9225 ∣ ub := by
          dsimp [ub, uBase]; rw [he5_eq, he41_eq, pow_add, pow_add]
          exact ⟨5 ^ (e5 - 2) * 41 ^ (e41 - 1) * 43 ^ e43 * 47 ^ e47, by ring⟩
        exact dvd_trans this (by rw [hn_eq]; exact ⟨q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5, by dsimp [u0]; ring⟩)
      exact hw.2 (pseudoperfect_of_sumProp hn_pos hw.1 T (Finset.Subset.trans hTsub (propDiv_subset_of_dvd hn_pos h9225_dvd)) hTsum)
    have hcop_q_308 : ∀ {q : ℕ}, q.Prime → 83 ≤ q → q.Coprime 308 := by
      intro q hq h83
      have hq2 : q.Coprime 2 := (Nat.coprime_primes hq (by decide : Nat.Prime 2)).2 (by omega)
      have hq7 : q.Coprime 7 := (Nat.coprime_primes hq (by decide : Nat.Prime 7)).2 (by omega)
      have hq11 : q.Coprime 11 := (Nat.coprime_primes hq (by decide : Nat.Prime 11)).2 (by omega)
      exact ((hq2.mul_right hq2).mul_right hq7).mul_right hq11
    have hu0_308 : u0.Coprime 308 := cop_308_base.mul_left (Nat.Coprime.pow_left a1 hq1_cop)
    have hu1_308 : u1.Coprime 308 := hu0_308.mul_left (Nat.Coprime.pow_left a2 (hcop_q_308 hq2_pr hq2_83))
    have hu2_308 : u2.Coprime 308 := hu1_308.mul_left (Nat.Coprime.pow_left a3 (hcop_q_308 hq3_pr hq3_83))
    have hu3_308 : u3.Coprime 308 := hu2_308.mul_left (Nat.Coprime.pow_left a4 (hcop_q_308 hq4_pr hq4_83))
    have hcop_u0_tail : u0.Coprime (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := by
      have c2 : u0.Coprime (q2 ^ a2) := (hq2_pr.coprime_iff_not_dvd.2 hq2_nd).symm.pow_right a2
      have c3 : u0.Coprime (q3 ^ a3) := (hq3_pr.coprime_iff_not_dvd.2 (fun h => hq3_nd (dvd_mul_of_dvd_left h _))).symm.pow_right a3
      have c4 : u0.Coprime (q4 ^ a4) := (hq4_pr.coprime_iff_not_dvd.2 (fun h => hq4_nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))).symm.pow_right a4
      have c5 : u0.Coprime (q5 ^ a5) := (hq5_pr.coprime_iff_not_dvd.2 (fun h => hq5_nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _))).symm.pow_right a5
      exact ((c2.mul_right c3).mul_right c4).mul_right c5
    have hcop_u1_tail : u1.Coprime (q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := by
      have c3 : u1.Coprime (q3 ^ a3) := (hq3_pr.coprime_iff_not_dvd.2 hq3_nd).symm.pow_right a3
      have c4 : u1.Coprime (q4 ^ a4) := (hq4_pr.coprime_iff_not_dvd.2 (fun h => hq4_nd (dvd_mul_of_dvd_left h _))).symm.pow_right a4
      have c5 : u1.Coprime (q5 ^ a5) := (hq5_pr.coprime_iff_not_dvd.2 (fun h => hq5_nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))).symm.pow_right a5
      exact (c3.mul_right c4).mul_right c5
    have hcop_u2_tail : u2.Coprime (q4 ^ a4 * q5 ^ a5) := by
      have c4 : u2.Coprime (q4 ^ a4) := (hq4_pr.coprime_iff_not_dvd.2 hq4_nd).symm.pow_right a4
      have c5 : u2.Coprime (q5 ^ a5) := (hq5_pr.coprime_iff_not_dvd.2 (fun h => hq5_nd (dvd_mul_of_dvd_left h _))).symm.pow_right a5
      exact c4.mul_right c5
    have hcop_u3_tail : u3.Coprime (q5 ^ a5) := (hq5_pr.coprime_iff_not_dvd.2 hq5_nd).symm.pow_right a5
    have hok0 : okB u0 s0 = true :=
      okB_of_prefix (by rw [hn_eq]; ring) hcop_u0_tail hu0_308 rfl hdef0 hD_eq hD_cases
    have hchk3 : chk3 u1 s1 (q2 + 2) = true := by
      simp only [chk4, hok0, ↓reduceIte] at hchk4
      have := qLoop_sound chk3
        (fun u s qlo => chk3 u s qlo = true) (fun _ _ _ h => h)
        15 3 u0 s0 q0 q2 a2 hchk4 hq0_83 hq0_q2
        (by rw [Nat.odd_iff.1 hq2_odd, hq0_odd]) hq2_pr ha2 hu0_q2_4 hokrem4 hu0_a2_q23
      simpa [u1, hs1_eq] using this
    have hok1 : okB u1 s1 = true :=
      okB_of_prefix (by dsimp [n, u3, u2]; ring) hcop_u1_tail hu1_308 rfl hdef1 hD_eq hD_cases
    have hchk2 : chk2 u2 s2 (q3 + 2) = true := by
      simp only [chk3, hok1, ↓reduceIte] at hchk3
      have := qLoop_sound chk2
        (fun u s qlo => chk2 u s qlo = true) (fun _ _ _ h => h)
        20 2 u1 s1 (q2 + 2) q3 a3 hchk3 (by omega) hq3_le
        (by rw [Nat.odd_iff.1 hq3_odd, Nat.add_mod_right q2 2, Nat.odd_iff.1 hq2_odd]) hq3_pr ha3 hu1_q3_3 hokrem3 hu1_a3_q32
      simpa [u2, hs2_eq] using this
    have hok2 : okB u2 s2 = true :=
      okB_of_prefix (by dsimp [n, u3]; ring) hcop_u2_tail hu2_308 rfl hdef2 hD_eq hD_cases
    have hchk1 : chk1 u3 s3 (q4 + 2) = true := by
      simp only [chk2, hok2, ↓reduceIte] at hchk2
      have := qLoop_sound chk1
        (fun u s qlo => chk1 u s qlo = true) (fun _ _ _ h => h)
        50 1 u2 s2 (q3 + 2) q4 a4 hchk2 (by omega) hq4_le
        (by rw [Nat.odd_iff.1 hq4_odd, Nat.add_mod_right q3 2, Nat.odd_iff.1 hq3_odd]) hq4_pr ha4 hu2_q4_2 hokrem2 hu2_a4_q41
      simpa [u3, hs3_eq] using this
    simp only [chk1, hdef3, ↓reduceIte] at hchk1
    have hs3_37 : 37 ≤ s3 := by
      have hu3_100 : 100 ≤ u3 := by
        have hp5 : 25 ≤ 5 ^ e5 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he5)
        have h95 : 100 ≤ 9 * 5 ^ e5 := by omega
        dsimp only [u3, u2, u1, u0, ub, uBase]
        exact le_trans h95 (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e41))
          (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e43))
            (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e47))
              (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq1_pr.pos a1))
                (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq2_pr.pos a2))
                  (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3))
                    (Nat.le_mul_of_pos_right _ (pow_pos hq4_pr.pos a4))))))))
      omega
    have hu3_q5_a5 : u3 * q5 ^ a5 < NB := hlt
    have hab_n2 : 2 * u3 * q5 ^ a5 < s3 * sigmaPE q5 a5 := by rw [mul_assoc, ← hsn_eq]; exact hab_n
    have hDeq2 : s3 * sigmaPE q5 a5 - 2 * u3 * q5 ^ a5 = D := by
      have hlin : 2 * u3 * q5 ^ a5 = 2 * (u3 * q5 ^ a5) := mul_assoc 2 u3 (q5 ^ a5)
      rw [← hsn_eq, hD_eq, hlin]; exact Nat.add_sub_cancel_left (2 * n) D
    have hle36 : s3 * sigmaPE q5 a5 - 2 * u3 * q5 ^ a5 ≤ 36 := by rw [hDeq2]; omega
    have hqb := last_q_bounds hs3_37 hdef3 (by omega) ha5 hab_n2 hle36
    have hstart := chk1Start_le hq5_le hdef3 hq5_odd hqb.1
    have hhi := le_chk1Hi hu3_pos hdef3 hu3_q5 hqb.2
    have hbad := lastQ_sound 20 u3 s3 (chk1Start u3 s3 (q4 + 2))
      (chk1Hi u3 s3) q5 hchk1 hstart.1 hhi hstart.2 hq5_pr hq5_83 a5 ha5 hu3_q5_a5 hab_n2
    rw [hDeq2] at hbad
    rcases hD_cases with h2 | h7 | h11 | h22 | h36
    · exact hbad.1 h2
    · exact hbad.2.1 h7
    · exact hbad.2.2.1 h11
    · exact hbad.2.2.2.1 h22
    · exact hbad.2.2.2.2 h36

theorem solve_rem3 {q2 q0 e5 e41 e43 e47 a1 a2 q3 a3 q4 a4 q5 a5 : ℕ}
    (hq2_pr : q2.Prime) (hq2_85 : 85 ≤ q2) (hq2_97 : q2 ≤ 97) (hq2_cop : q2.Coprime 308)
    (hq0_83 : 83 ≤ q0) (hq0_odd : q0 % 2 = 1) (hq0_q3 : q0 ≤ q3)
    (he5 : 2 ≤ e5) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47) (_ha1 : 1 ≤ a1) (_ha2 : 1 ≤ a2)
    (hq3_le : q2 + 2 ≤ q3) (hq3_pr : q3.Prime) (hq3_odd : Odd q3) (ha3 : 1 ≤ a3)
    (hq4_le : q3 + 2 ≤ q4) (hq4_pr : q4.Prime) (hq4_odd : Odd q4) (ha4 : 1 ≤ a4)
    (hq5_le : q4 + 2 ≤ q5) (hq5_pr : q5.Prime) (hq5_odd : Odd q5) (ha5 : 1 ≤ a5)
    (hlt : uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 < NB)
    (hw : (uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5).Weird)
    (hdef : ∀ d ∈ (uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5).properDivisors, d.Deficient)
    (hchecks : chk3 (uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2) (sBase e5 e41 e43 e47 * sigmaPE 83 a1 * sigmaPE q2 a2) q0 = true ∧
      (if okL (uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2) then
        lchk3 (uBase e5 e41 e43 e47 * 83 ^ a1 * q2 ^ a2) (sBase e5 e41 e43 e47 * sigmaPE 83 a1 * sigmaPE q2 a2) q0
       else true) = true) : False := by
  set ub := uBase e5 e41 e43 e47
  set u0 : ℕ := ub * 83 ^ a1
  set u1 : ℕ := u0 * q2 ^ a2
  set u2 : ℕ := u1 * q3 ^ a3
  set u3 : ℕ := u2 * q4 ^ a4
  set n : ℕ := u3 * q5 ^ a5
  have hn_eq : n = u1 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by dsimp [n, u3, u2]
  have hub_pos : 0 < ub := by dsimp [ub, uBase]; positivity
  have h83_pr : (83 : ℕ).Prime := by decide
  have hu0_pos : 0 < u0 := Nat.mul_pos hub_pos (pow_pos h83_pr.pos a1)
  have hu1_pos : 0 < u1 := Nat.mul_pos hu0_pos (pow_pos hq2_pr.pos a2)
  have hu2_pos : 0 < u2 := Nat.mul_pos hu1_pos (pow_pos hq3_pr.pos a3)
  have hu3_pos : 0 < u3 := Nat.mul_pos hu2_pos (pow_pos hq4_pr.pos a4)
  have hn_pos : 0 < n := Nat.mul_pos hu3_pos (pow_pos hq5_pr.pos a5)
  have hq3_83 : 83 ≤ q3 := le_trans hq0_83 hq0_q3
  have hq4_83 : 83 ≤ q4 := le_trans hq3_83 (le_trans (Nat.le_add_right q3 2) hq4_le)
  have hq5_83 : 83 ≤ q5 := le_trans hq4_83 (le_trans (Nat.le_add_right q4 2) hq5_le)
  have h83_nd : ¬ 83 ∣ ub := not_dvd_base h83_pr (by decide)
  have hq2_nd : ¬ q2 ∣ u0 := by
    intro hd
    rcases hq2_pr.dvd_mul.1 hd with hubd | h83d
    · exact not_dvd_base hq2_pr (by omega) hubd
    · rcases h83_pr.eq_one_or_self_of_dvd q2 (hq2_pr.dvd_of_dvd_pow h83d) with h1 | hqeq
      · exact hq2_pr.ne_one h1
      · omega
  have hcop_q_u1 : ∀ {q : ℕ}, q.Prime → q2 + 2 ≤ q → ¬ q ∣ u1 := by
    intro q hq hle hd
    rcases hq.dvd_mul.1 hd with hu0d | hq2d
    · rcases hq.dvd_mul.1 hu0d with hubd | h83d
      · exact not_dvd_base hq (by omega) hubd
      · rcases h83_pr.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h83d) with h1 | hqeq
        · exact hq.ne_one h1
        · omega
    · rcases hq2_pr.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hq2d) with h1 | hqeq
      · exact hq.ne_one h1
      · omega
  have hq3_nd : ¬ q3 ∣ u1 := hcop_q_u1 hq3_pr hq3_le
  have hq4_nd : ¬ q4 ∣ u2 := by
    intro hd
    rcases hq4_pr.dvd_mul.1 hd with hu1d | hq3d
    · exact hcop_q_u1 hq4_pr (le_trans hq3_le (le_trans (Nat.le_add_right q3 2) hq4_le)) hu1d
    · rcases hq3_pr.eq_one_or_self_of_dvd q4 (hq4_pr.dvd_of_dvd_pow hq3d) with h1 | hqeq
      · exact hq4_pr.ne_one h1
      · omega
  have hq5_nd : ¬ q5 ∣ u3 := by
    intro hd
    rcases hq5_pr.dvd_mul.1 hd with hu2d | hq4d
    · rcases hq5_pr.dvd_mul.1 hu2d with hu1d | hq3d
      · exact hcop_q_u1 hq5_pr (le_trans hq3_le (le_trans (Nat.le_add_right q3 2) (le_trans hq4_le (le_trans (Nat.le_add_right q4 2) hq5_le)))) hu1d
      · rcases hq3_pr.eq_one_or_self_of_dvd q5 (hq5_pr.dvd_of_dvd_pow hq3d) with h1 | hqeq
        · exact hq5_pr.ne_one h1
        · omega
    · rcases hq4_pr.eq_one_or_self_of_dvd q5 (hq5_pr.dvd_of_dvd_pow hq4d) with h1 | hqeq
      · exact hq5_pr.ne_one h1
      · omega
  have hsub_eq : sumDivs ub = sBase e5 e41 e43 e47 := sumDivs_base
  have hs0_eq : sumDivs u0 = sBase e5 e41 e43 e47 * sigmaPE 83 a1 := by
    rw [← hsub_eq]; exact sumDivs_mul_prime_pow h83_pr h83_nd
  set s0 : ℕ := sumDivs u0
  set s1 : ℕ := sumDivs u1
  set s2 : ℕ := sumDivs u2
  set s3 : ℕ := sumDivs u3
  have hs1_eq : s1 = s0 * sigmaPE q2 a2 := sumDivs_mul_prime_pow hq2_pr hq2_nd
  have hs2_eq : s2 = s1 * sigmaPE q3 a3 := sumDivs_mul_prime_pow hq3_pr hq3_nd
  have hs3_eq : s3 = s2 * sigmaPE q4 a4 := sumDivs_mul_prime_pow hq4_pr hq4_nd
  have hsn_eq : sumDivs n = s3 * sigmaPE q5 a5 := sumDivs_mul_prime_pow hq5_pr hq5_nd
  have hinv0 : 19 * u0 ≤ 10 * s0 := by
    rw [hs0_eq]
    have hinv_b := inv_base he5 he41 he43 he47
    calc 19 * (ub * 83 ^ a1) = (19 * ub) * 83 ^ a1 := by ring
      _ ≤ (10 * sBase e5 e41 e43 e47) * sigmaPE 83 a1 := Nat.mul_le_mul hinv_b (pow_le_sigmaPE 83 a1)
      _ = 10 * (sBase e5 e41 e43 e47 * sigmaPE 83 a1) := by ring
  have hinv1 : 19 * u1 ≤ 10 * s1 := by
    rw [hs1_eq]; calc 19 * (u0 * q2 ^ a2) = (19 * u0) * q2 ^ a2 := by ring
      _ ≤ (10 * s0) * sigmaPE q2 a2 := Nat.mul_le_mul hinv0 (pow_le_sigmaPE q2 a2)
      _ = 10 * (s0 * sigmaPE q2 a2) := by ring
  have hinv2 : 19 * u2 ≤ 10 * s2 := by
    rw [hs2_eq]; calc 19 * (u1 * q3 ^ a3) = (19 * u1) * q3 ^ a3 := by ring
      _ ≤ (10 * s1) * sigmaPE q3 a3 := Nat.mul_le_mul hinv1 (pow_le_sigmaPE q3 a3)
      _ = 10 * (s1 * sigmaPE q3 a3) := by ring
  have hinv3 : 19 * u3 ≤ 10 * s3 := by
    rw [hs3_eq]; calc 19 * (u2 * q4 ^ a4) = (19 * u2) * q4 ^ a4 := by ring
      _ ≤ (10 * s2) * sigmaPE q4 a4 := Nat.mul_le_mul hinv2 (pow_le_sigmaPE q4 a4)
      _ = 10 * (s2 * sigmaPE q4 a4) := by ring
  have hdef1 : s1 < 2 * u1 := by
    have hmem : u1 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨?_, ?_⟩
      · exact ⟨q3 ^ a3 * q4 ^ a4 * q5 ^ a5, by dsimp [n, u3, u2]; ring⟩
      · have h3 : 83 ≤ q3 ^ a3 := le_trans hq3_83 (Nat.le_self_pow (by omega) q3)
        have h35 : 83 ≤ q3 ^ a3 * q4 ^ a4 * q5 ^ a5 :=
          le_trans (le_trans h3 (Nat.le_mul_of_pos_right _ (pow_pos hq4_pr.pos a4)))
            (Nat.le_mul_of_pos_right _ (pow_pos hq5_pr.pos a5))
        calc u1 = u1 * 1 := (mul_one u1).symm
          _ < u1 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := Nat.mul_lt_mul_of_pos_left (by omega) hu1_pos
          _ = n := by dsimp [n, u3, u2]; ring
    have hd := hdef u1 hmem; change sumProp u1 < u1 at hd
    dsimp only [s1]; rw [sumDivs_eq_sumProp_add u1]; omega
  have hdef2 : s2 < 2 * u2 := by
    have hmem : u2 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨?_, ?_⟩
      · exact ⟨q4 ^ a4 * q5 ^ a5, by dsimp [n, u3]; ring⟩
      · have h4 : 83 ≤ q4 ^ a4 := le_trans hq4_83 (Nat.le_self_pow (by omega) q4)
        have h45 : 83 ≤ q4 ^ a4 * q5 ^ a5 := le_trans h4 (Nat.le_mul_of_pos_right _ (pow_pos hq5_pr.pos a5))
        calc u2 = u2 * 1 := (mul_one u2).symm
          _ < u2 * (q4 ^ a4 * q5 ^ a5) := Nat.mul_lt_mul_of_pos_left (by omega) hu2_pos
          _ = n := by dsimp [n, u3]; ring
    have hd := hdef u2 hmem; change sumProp u2 < u2 at hd
    dsimp only [s2]; rw [sumDivs_eq_sumProp_add u2]; omega
  have hdef3 : s3 < 2 * u3 := by
    have hmem : u3 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]; refine ⟨dvd_mul_right u3 _, ?_⟩
      · have h5 : 83 ≤ q5 ^ a5 := le_trans hq5_83 (Nat.le_self_pow (by omega) q5)
        calc u3 = u3 * 1 := (mul_one u3).symm
          _ < u3 * q5 ^ a5 := Nat.mul_lt_mul_of_pos_left (by omega) hu3_pos
    have hd := hdef u3 hmem; change sumProp u3 < u3 at hd
    dsimp only [s3]; rw [sumDivs_eq_sumProp_add u3]; omega
  have hs1_full : s1 = sBase e5 e41 e43 e47 * sigmaPE 83 a1 * sigmaPE q2 a2 := by rw [hs1_eq, hs0_eq]
  have hchk3 : chk3 u1 s1 q0 = true := by simpa only [u1, u0, ub, s1, hs1_full] using hchecks.1
  have hlchk3_if : (if okL u1 then lchk3 u1 s1 q0 else true) = true := by
    have h2 := hchecks.2; rw [← hs1_full] at h2; exact h2
  set D : ℕ := sumProp n - n
  have hab_n : 2 * n < sumDivs n := by
    rw [sumDivs_eq_sumProp_add n]; have := hw.1; change n < sumProp n at this; omega
  have hD_eq : sumDivs n = 2 * n + D := by
    have hle : n ≤ sumProp n := le_of_lt hw.1
    rw [sumDivs_eq_sumProp_add n]; dsimp only [D]; omega
  have h3_b : 3 ∣ ub := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _
  have h3_0 : 3 ∣ u0 := dvd_mul_of_dvd_left h3_b _
  have h3_1 : 3 ∣ u1 := dvd_mul_of_dvd_left h3_0 _
  have h3_2 : 3 ∣ u2 := dvd_mul_of_dvd_left h3_1 _
  have h3_3 : 3 ∣ u3 := dvd_mul_of_dvd_left h3_2 _
  have hy3 : ysPred [(q3, a3), (q4, a4), (q5, a5)] q3 :=
    ⟨le_rfl, by omega, hq3_pr, hq3_odd, ha3, ⟨hq4_le, by omega, hq4_pr, hq4_odd, ha4, ⟨hq5_le, by omega, hq5_pr, hq5_odd, ha5, trivial⟩⟩⟩
  have hy2 : ysPred [(q4, a4), (q5, a5)] q4 :=
    ⟨le_rfl, by omega, hq4_pr, hq4_odd, ha4, ⟨hq5_le, by omega, hq5_pr, hq5_odd, ha5, trivial⟩⟩
  have hokrem3 : okRem u1 s1 q3 3 = true := by
    have hp_eq : prodP [(q3, a3), (q4, a4), (q5, a5)] = q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by simp [prodP]; ring
    have hs_eq : prodS [(q3, a3), (q4, a4), (q5, a5)] = sigmaPE q3 a3 * sigmaPE q4 a4 * sigmaPE q5 a5 := by simp [prodS]; ring
    have hab3 : 2 * (u1 * prodP [(q3, a3), (q4, a4), (q5, a5)]) < s1 * prodS [(q3, a3), (q4, a4), (q5, a5)] := by
      have heq1 : u1 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5) = n := by rw [hn_eq]; ring
      rw [hp_eq, hs_eq, heq1]; rw [hsn_eq, hs3_eq, hs2_eq] at hab_n; convert hab_n using 1; ring
    exact okRem_of_abundant (by omega) hy3 hab3
  have hokrem2 : okRem u2 s2 q4 2 = true := by
    have hp_eq : prodP [(q4, a4), (q5, a5)] = q4 ^ a4 * q5 ^ a5 := by simp [prodP]
    have hs_eq : prodS [(q4, a4), (q5, a5)] = sigmaPE q4 a4 * sigmaPE q5 a5 := by simp [prodS]
    have hab2 : 2 * (u2 * prodP [(q4, a4), (q5, a5)]) < s2 * prodS [(q4, a4), (q5, a5)] := by
      rw [hp_eq, hs_eq]; rw [hsn_eq, hs3_eq] at hab_n
      have heq2 : u2 * (q4 ^ a4 * q5 ^ a5) = n := by dsimp [n, u3]; ring
      rw [heq2]; convert hab_n using 1; ring
    exact okRem_of_abundant (by omega) hy2 hab2
  have hu1_q3_3 : u1 * q3 ^ 3 < NB := by
    have h3 : q3 ≤ q3 ^ a3 := Nat.le_self_pow (by omega) q3
    have h4 : q3 ≤ q4 ^ a4 := le_trans (le_trans (Nat.le_add_right q3 2) hq4_le) (Nat.le_self_pow (by omega) q4)
    have h5 : q3 ≤ q5 ^ a5 := le_trans (le_trans (Nat.le_add_right q3 2) (le_trans hq4_le (le_trans (Nat.le_add_right q4 2) hq5_le))) (Nat.le_self_pow (by omega) q5)
    have : u1 * q3 ^ 3 ≤ n := by
      rw [hn_eq]; calc u1 * q3 ^ 3 = u1 * q3 * q3 * q3 := by ring
        _ ≤ u1 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u1 h3) h4) h5
    exact lt_of_le_of_lt this hlt
  have hu1_a3_q32 : u1 * q3 ^ a3 * (q3 + 2) ^ 2 < NB := by
    have h4 : q3 + 2 ≤ q4 ^ a4 := le_trans hq4_le (Nat.le_self_pow (by omega) q4)
    have h5 : q3 + 2 ≤ q5 ^ a5 := le_trans hq4_le (le_trans (Nat.le_add_right q4 2) (le_trans hq5_le (Nat.le_self_pow (by omega) q5)))
    have : u1 * q3 ^ a3 * (q3 + 2) ^ 2 ≤ n := by
      rw [hn_eq]; calc u1 * q3 ^ a3 * (q3 + 2) ^ 2 = (u1 * q3 ^ a3) * (q3 + 2) * (q3 + 2) := by ring
        _ ≤ (u1 * q3 ^ a3) * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) h5
    exact lt_of_le_of_lt this hlt
  have hu2_q4_2 : u2 * q4 ^ 2 < NB := by
    have h4 : q4 ≤ q4 ^ a4 := Nat.le_self_pow (by omega) q4
    have h5 : q4 ≤ q5 ^ a5 := le_trans (le_trans (Nat.le_add_right q4 2) hq5_le) (Nat.le_self_pow (by omega) q5)
    have : u2 * q4 ^ 2 ≤ n := by
      dsimp [n, u3]; calc u2 * q4 ^ 2 = u2 * q4 * q4 := by ring
        _ ≤ u2 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul_left u2 h4) h5
    exact lt_of_le_of_lt this hlt
  have hu2_a4_q41 : u2 * q4 ^ a4 * (q4 + 2) ^ 1 < NB := by
    have h5 : q4 + 2 ≤ q5 ^ a5 := le_trans hq5_le (Nat.le_self_pow (by omega) q5)
    have : u2 * q4 ^ a4 * (q4 + 2) ^ 1 ≤ n := by
      rw [pow_one]; dsimp [n, u3]; exact Nat.mul_le_mul_left _ h5
    exact lt_of_le_of_lt this hlt
  have hu3_q5 : u3 * q5 < NB := by
    have h5 : q5 ≤ q5 ^ a5 := Nat.le_self_pow (by omega) q5
    have : u3 * q5 ≤ n := by dsimp [n]; exact Nat.mul_le_mul_left u3 h5
    exact lt_of_le_of_lt this hlt
  by_cases h37 : 37 ≤ D
  · have hcov_b : Cov ub := cov_slot_base he5 he41 he43 he47
    have hsp_b : 7701 ≤ sumProp ub := sumProp_base_ge he5 he41 he43 he47
    have hcov0 : Cov u0 := cov_qlift h83_pr (by decide) h83_nd h3_b hub_pos hcov_b (by omega) a1
    have hsp_0 : 7701 ≤ sumProp u0 := le_trans hsp_b (sumProp_le_of_dvd hu0_pos (dvd_mul_right ub _))
    have hcov1 : Cov u1 := cov_qlift hq2_pr (by omega) hq2_nd h3_0 hu0_pos hcov0 (by omega) a2
    have hnoFail1 : u1 + 39 * q3 + 37 ≤ s1 := by
      by_cases hok1 : okL u1 = true
      · simp only [hok1, ↓reduceIte, lchk3, hdef1, Bool.and_eq_true] at hlchk3_if
        exact nodeOK_sound hlchk3_if.1 hq0_q3 (by omega) (by omega) hu1_q3_3 hokrem3
      · simp only [okL, decide_eq_true_eq, not_lt] at hok1
        have hu1q3 : u1 * q3 < NB := by
          have h3 : q3 ≤ q3 ^ a3 := Nat.le_self_pow (by omega) q3
          have h4 : 1 ≤ q4 ^ a4 := Nat.one_le_pow a4 q4 hq4_pr.pos
          have h5 : 1 ≤ q5 ^ a5 := Nat.one_le_pow a5 q5 hq5_pr.pos
          have : u1 * q3 ≤ n := by
            rw [hn_eq]; calc u1 * q3 = u1 * q3 * 1 * 1 := by ring
              _ ≤ u1 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left u1 h3) h4) h5
          exact lt_of_le_of_lt this hlt
        exact deep_noFail hq3_83 hinv1 hu1q3 hok1
    have hbig1 : 39 * q3 + 37 ≤ sumProp u1 := by
      have : (39 * q3 + 37) + u1 ≤ sumProp u1 + u1 := by rw [← sumDivs_eq_sumProp_add u1]; omega
      exact Nat.le_of_add_le_add_right this
    have hcov2 : Cov u2 := cov_qlift hq3_pr (by omega) hq3_nd h3_1 hu1_pos hcov1 hbig1 a3
    have hlchk2_if : (if okL u2 then lchk2 u2 s2 (q3 + 2) else true) = true := by
      by_cases hok1 : okL u1 = true
      · simp only [hok1, ↓reduceIte, lchk3, hdef1, Bool.and_eq_true] at hlchk3_if
        have hqloop := qLoopL_sound
          (fun u s qlo => if okL u then lchk2 u s qlo else true)
          (fun u s qlo => (if okL u then lchk2 u s qlo else true) = true)
          (fun _ _ _ h => h) (fun _ _ _ h => by simp [h])
          20 2 u1 s1 q0 q3 a3 hlchk3_if.2 hq0_83 hq0_q3
          (by rw [Nat.odd_iff.1 hq3_odd, hq0_odd]) hq3_pr ha3 hu1_q3_3 hokrem3 hu1_a3_q32
        simpa [u2, hs2_eq] using hqloop
      · simp only [okL, decide_eq_true_eq, not_lt] at hok1
        have hok2_f : okL u2 = false := by
          simp only [okL, decide_eq_false_iff_not, not_lt]
          have : u1 ≤ u2 := Nat.le_mul_of_pos_right u1 (pow_pos hq3_pr.pos a3)
          exact le_trans hok1 (Nat.mul_le_mul this this)
        simp [hok2_f]
    have hnoFail2 : u2 + 39 * q4 + 37 ≤ s2 := by
      by_cases hok2 : okL u2 = true
      · simp only [hok2, ↓reduceIte, lchk2, hdef2, Bool.and_eq_true] at hlchk2_if
        exact nodeOK_sound hlchk2_if.1 hq4_le (by omega) (by omega) hu2_q4_2 hokrem2
      · simp only [okL, decide_eq_true_eq, not_lt] at hok2
        have hu2q4 : u2 * q4 < NB := by
          have h4 : q4 ≤ q4 ^ a4 := Nat.le_self_pow (by omega) q4
          have h5 : 1 ≤ q5 ^ a5 := Nat.one_le_pow a5 q5 hq5_pr.pos
          have : u2 * q4 ≤ n := by
            dsimp [n, u3]; calc u2 * q4 = u2 * q4 * 1 := by ring
              _ ≤ u2 * q4 ^ a4 * q5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul_left u2 h4) h5
          exact lt_of_le_of_lt this hlt
        exact deep_noFail hq4_83 hinv2 hu2q4 hok2
    have hbig2 : 39 * q4 + 37 ≤ sumProp u2 := by
      have : (39 * q4 + 37) + u2 ≤ sumProp u2 + u2 := by rw [← sumDivs_eq_sumProp_add u2]; omega
      exact Nat.le_of_add_le_add_right this
    have hcov3 : Cov u3 := cov_qlift hq4_pr (by omega) hq4_nd h3_2 hu2_pos hcov2 hbig2 a4
    have hlchk1_if : (if okL u3 then lchk1 u3 s3 (q4 + 2) else true) = true := by
      by_cases hok2 : okL u2 = true
      · simp only [hok2, ↓reduceIte, lchk2, hdef2, Bool.and_eq_true] at hlchk2_if
        have hqloop := qLoopL_sound
          (fun u s qlo => if okL u then lchk1 u s qlo else true)
          (fun u s qlo => (if okL u then lchk1 u s qlo else true) = true)
          (fun _ _ _ h => h) (fun _ _ _ h => by simp [h])
          50 1 u2 s2 (q3 + 2) q4 a4 hlchk2_if.2 (by omega) hq4_le
          (by rw [Nat.odd_iff.1 hq4_odd, Nat.add_mod_right q3 2, Nat.odd_iff.1 hq3_odd]) hq4_pr ha4 hu2_q4_2 hokrem2 hu2_a4_q41
        simpa [u3, hs3_eq] using hqloop
      · simp only [okL, decide_eq_true_eq, not_lt] at hok2
        have hok3_f : okL u3 = false := by
          simp only [okL, decide_eq_false_iff_not, not_lt]
          have : u2 ≤ u3 := Nat.le_mul_of_pos_right u2 (pow_pos hq4_pr.pos a4)
          exact le_trans hok2 (Nat.mul_le_mul this this)
        simp [hok3_f]
    have hnoFail3 : u3 + 39 * q5 + 37 ≤ s3 := by
      by_cases hok3 : okL u3 = true
      · simp only [hok3, ↓reduceIte, lchk1, hdef3, ↓reduceIte] at hlchk1_if
        have hrem1 : okRem u3 s3 q5 1 = true := by
          simp only [okRem, remDen, remNum, mul_one, decide_eq_true_eq]
          have hmul_sig : (q5 - 1) * sigmaPE q5 a5 < q5 * q5 ^ a5 := by
            have hsig := mul_sub_sigmaPE q5 a5 (by omega); rw [pow_succ'] at hsig; omega
          have hmul : (2 * u3 * (q5 - 1)) * q5 ^ a5 < (s3 * q5) * q5 ^ a5 := by
            calc (2 * u3 * (q5 - 1)) * q5 ^ a5 = 2 * (u3 * q5 ^ a5) * (q5 - 1) := by ring
              _ < sumDivs n * (q5 - 1) := Nat.mul_lt_mul_of_pos_right hab_n (by omega)
              _ = s3 * ((q5 - 1) * sigmaPE q5 a5) := by rw [hsn_eq]; ring
              _ < s3 * (q5 * q5 ^ a5) := by
                have hs3_pos : 0 < s3 := by
                  refine Nat.pos_of_ne_zero (fun hs0 => ?_)
                  have := lt_of_le_of_lt (Nat.zero_le _) hab_n
                  rw [hsn_eq, hs0, zero_mul] at this; exact Nat.lt_irrefl 0 this
                exact Nat.mul_lt_mul_of_pos_left hmul_sig hs3_pos
              _ = (s3 * q5) * q5 ^ a5 := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        exact nodeOK_sound hlchk1_if hq5_le (by omega) (by omega) (by simpa only [pow_one] using hu3_q5) hrem1
      · simp only [okL, decide_eq_true_eq, not_lt] at hok3
        exact deep_noFail hq5_83 hinv3 hu3_q5 hok3
    have hbig3 : 39 * q5 + 37 ≤ sumProp u3 := by
      have : (39 * q5 + 37) + u3 ≤ sumProp u3 + u3 := by rw [← sumDivs_eq_sumProp_add u3]; omega
      exact Nat.le_of_add_le_add_right this
    have hcovn : Cov n := cov_qlift hq5_pr (by omega) hq5_nd h3_3 hu3_pos hcov3 hbig3 a5
    have hu1_37 : 37 ≤ u1 := by
      have hp5 : 25 ≤ 5 ^ e5 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he5)
      have h95 : 37 ≤ 9 * 5 ^ e5 := by omega
      dsimp only [u1, u0, ub, uBase]
      exact le_trans h95 (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e41))
        (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e43))
          (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e47))
            (le_trans (Nat.le_mul_of_pos_right _ (pow_pos h83_pr.pos a1))
              (Nat.le_mul_of_pos_right _ (pow_pos hq2_pr.pos a2))))))
    have hu1_le_n : u1 ≤ n := by
      rw [hn_eq]
      exact le_trans (Nat.le_mul_of_pos_right u1 (pow_pos hq3_pr.pos a3))
        (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq4_pr.pos a4))
          (Nat.le_mul_of_pos_right _ (pow_pos hq5_pr.pos a5)))
    exact not_weird_of_cov (le_trans hu1_37 hu1_le_n) hcovn hw h37
  · have hD_lt37 : D < 37 := lt_of_not_ge h37
    have hD_pos : 0 < D := Nat.sub_pos_of_lt hw.1
    have hD_cases : D = 2 ∨ D = 7 ∨ D = 11 ∨ D = 22 ∨ D = 36 := by
      by_contra hnot
      have hne2 : D ≠ 2 := fun h => hnot (Or.inl h)
      have hne7 : D ≠ 7 := fun h => hnot (Or.inr (Or.inl h))
      have hne11 : D ≠ 11 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hne22 : D ≠ 22 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hne36 : D ≠ 36 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      obtain ⟨T, hTsub, hTsum⟩ := small_cov_9225 hD_pos hD_lt37 hne2 hne7 hne11 hne22 hne36
      have h9225_dvd : 9225 ∣ n := by
        have he5_eq : e5 = 2 + (e5 - 2) := by omega
        have he41_eq : e41 = 1 + (e41 - 1) := by omega
        have : 9225 ∣ ub := by
          dsimp [ub, uBase]; rw [he5_eq, he41_eq, pow_add, pow_add]
          exact ⟨5 ^ (e5 - 2) * 41 ^ (e41 - 1) * 43 ^ e43 * 47 ^ e47, by ring⟩
        exact dvd_trans this (by rw [hn_eq]; exact ⟨83 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5, by dsimp [u1, u0]; ring⟩)
      exact hw.2 (pseudoperfect_of_sumProp hn_pos hw.1 T (Finset.Subset.trans hTsub (propDiv_subset_of_dvd hn_pos h9225_dvd)) hTsum)
    have hcop_q_308 : ∀ {q : ℕ}, q.Prime → 83 ≤ q → q.Coprime 308 := by
      intro q hq h83
      have hq2 : q.Coprime 2 := (Nat.coprime_primes hq (by decide : Nat.Prime 2)).2 (by omega)
      have hq7 : q.Coprime 7 := (Nat.coprime_primes hq (by decide : Nat.Prime 7)).2 (by omega)
      have hq11 : q.Coprime 11 := (Nat.coprime_primes hq (by decide : Nat.Prime 11)).2 (by omega)
      exact ((hq2.mul_right hq2).mul_right hq7).mul_right hq11
    have hu0_308 : u0.Coprime 308 := cop_308_base.mul_left (Nat.Coprime.pow_left a1 (by decide))
    have hu1_308 : u1.Coprime 308 := hu0_308.mul_left (Nat.Coprime.pow_left a2 hq2_cop)
    have hu2_308 : u2.Coprime 308 := hu1_308.mul_left (Nat.Coprime.pow_left a3 (hcop_q_308 hq3_pr hq3_83))
    have hu3_308 : u3.Coprime 308 := hu2_308.mul_left (Nat.Coprime.pow_left a4 (hcop_q_308 hq4_pr hq4_83))
    have hcop_u1_tail : u1.Coprime (q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := by
      have c3 : u1.Coprime (q3 ^ a3) := (hq3_pr.coprime_iff_not_dvd.2 hq3_nd).symm.pow_right a3
      have c4 : u1.Coprime (q4 ^ a4) := (hq4_pr.coprime_iff_not_dvd.2 (fun h => hq4_nd (dvd_mul_of_dvd_left h _))).symm.pow_right a4
      have c5 : u1.Coprime (q5 ^ a5) := (hq5_pr.coprime_iff_not_dvd.2 (fun h => hq5_nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))).symm.pow_right a5
      exact (c3.mul_right c4).mul_right c5
    have hcop_u2_tail : u2.Coprime (q4 ^ a4 * q5 ^ a5) := by
      have c4 : u2.Coprime (q4 ^ a4) := (hq4_pr.coprime_iff_not_dvd.2 hq4_nd).symm.pow_right a4
      have c5 : u2.Coprime (q5 ^ a5) := (hq5_pr.coprime_iff_not_dvd.2 (fun h => hq5_nd (dvd_mul_of_dvd_left h _))).symm.pow_right a5
      exact c4.mul_right c5
    have hcop_u3_tail : u3.Coprime (q5 ^ a5) := (hq5_pr.coprime_iff_not_dvd.2 hq5_nd).symm.pow_right a5
    have ok_chk_init : okB u1 s1 = true :=
      okB_of_prefix (by rw [hn_eq]; ring) hcop_u1_tail hu1_308 rfl hdef1 hD_eq hD_cases
    have hchk2 : chk2 u2 s2 (q3 + 2) = true := by
      simp only [chk3, ok_chk_init, ↓reduceIte] at hchk3
      have := qLoop_sound chk2
        (fun u s qlo => chk2 u s qlo = true) (fun _ _ _ h => h)
        20 2 u1 s1 q0 q3 a3 hchk3 hq0_83 hq0_q3
        (by rw [Nat.odd_iff.1 hq3_odd, hq0_odd]) hq3_pr ha3 hu1_q3_3 hokrem3 hu1_a3_q32
      simpa [u2, hs2_eq] using this
    have hok2 : okB u2 s2 = true :=
      okB_of_prefix (by dsimp [n, u3]; ring) hcop_u2_tail hu2_308 rfl hdef2 hD_eq hD_cases
    have hchk1 : chk1 u3 s3 (q4 + 2) = true := by
      simp only [chk2, hok2, ↓reduceIte] at hchk2
      have := qLoop_sound chk1
        (fun u s qlo => chk1 u s qlo = true) (fun _ _ _ h => h)
        50 1 u2 s2 (q3 + 2) q4 a4 hchk2 (by omega) hq4_le
        (by rw [Nat.odd_iff.1 hq4_odd, Nat.add_mod_right q3 2, Nat.odd_iff.1 hq3_odd]) hq4_pr ha4 hu2_q4_2 hokrem2 hu2_a4_q41
      simpa [u3, hs3_eq] using this
    simp only [chk1, hdef3, ↓reduceIte] at hchk1
    have hs3_37 : 37 ≤ s3 := by
      have hu3_100 : 100 ≤ u3 := by
        have hp5 : 25 ≤ 5 ^ e5 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he5)
        have h95 : 100 ≤ 9 * 5 ^ e5 := by omega
        dsimp only [u3, u2, u1, u0, ub, uBase]
        exact le_trans h95 (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e41))
          (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e43))
            (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) e47))
              (le_trans (Nat.le_mul_of_pos_right _ (pow_pos h83_pr.pos a1))
                (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq2_pr.pos a2))
                  (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hq3_pr.pos a3))
                    (Nat.le_mul_of_pos_right _ (pow_pos hq4_pr.pos a4))))))))
      omega
    have hu3_q5_a5 : u3 * q5 ^ a5 < NB := hlt
    have hab_n2 : 2 * u3 * q5 ^ a5 < s3 * sigmaPE q5 a5 := by rw [mul_assoc, ← hsn_eq]; exact hab_n
    have hDeq2 : s3 * sigmaPE q5 a5 - 2 * u3 * q5 ^ a5 = D := by
      have hlin : 2 * u3 * q5 ^ a5 = 2 * (u3 * q5 ^ a5) := mul_assoc 2 u3 (q5 ^ a5)
      rw [← hsn_eq, hD_eq, hlin]; exact Nat.add_sub_cancel_left (2 * n) D
    have hle36 : s3 * sigmaPE q5 a5 - 2 * u3 * q5 ^ a5 ≤ 36 := by rw [hDeq2]; omega
    have hqb := last_q_bounds hs3_37 hdef3 (by omega) ha5 hab_n2 hle36
    have hstart := chk1Start_le hq5_le hdef3 hq5_odd hqb.1
    have hhi := le_chk1Hi hu3_pos hdef3 hu3_q5 hqb.2
    have hbad := lastQ_sound 20 u3 s3 (chk1Start u3 s3 (q4 + 2))
      (chk1Hi u3 s3) q5 hchk1 hstart.1 hhi hstart.2 hq5_pr hq5_83 a5 ha5 hu3_q5_a5 hab_n2
    rw [hDeq2] at hbad
    rcases hD_cases with h2 | h7 | h11 | h22 | h36
    · exact hbad.1 h2
    · exact hbad.2.1 h7
    · exact hbad.2.2.1 h11
    · exact hbad.2.2.2.1 h22
    · exact hbad.2.2.2.2 h36

end OddWeird470C349H1


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨h99, h83⟩ xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hprimes, hpair⟩ n hlt hw hdef
  have hxs_orig := hxs
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hxs
  rcases hxs with ⟨hx0, hx1, hx2, hx3, hx4⟩
  rcases x0 with ⟨p0, e0⟩
  rcases x1 with ⟨p1, e5⟩
  rcases x2 with ⟨p2, e41⟩
  rcases x3 with ⟨p3, e43⟩
  rcases x4 with ⟨p4, e47⟩
  dsimp at hx0 hx1 hx2 hx3 hx4
  rcases hx0 with ⟨_, rfl, _, rfl⟩
  rcases hx1 with ⟨_, rfl, he5⟩
  rcases hx2 with ⟨_, rfl, he41⟩
  rcases hx3 with ⟨_, rfl, he43⟩
  rcases hx4 with ⟨_, rfl, he47⟩
  have hys_len_orig := hys_len
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩ <;> simp at hys_len
  rcases y1 with ⟨q1, a1⟩
  rcases y2 with ⟨q2, a2⟩
  rcases y3 with ⟨q3, a3⟩
  rcases y4 with ⟨q4, a4⟩
  rcases y5 with ⟨q5, a5⟩
  dsimp [List.foldr] at hys_fold
  rcases hys_fold with ⟨hq1_75, hq1_2, hq1_pr, hq1_odd, ha1,
    hq2_le, hq2_2, hq2_pr, hq2_odd, ha2, hq3_le, hq3_2, hq3_pr, hq3_odd, ha3,
    hq4_le, hq4_2, hq4_pr, hq4_odd, ha4, hq5_le, hq5_2, hq5_pr, hq5_odd, ha5, _⟩
  by_cases hge99 : 99 ≤ q1
  · exact h99 [(3, 2), (5, e5), (41, e41), (43, e43), (47, e47)] [(q1, a1), (q2, a2), (q3, a3), (q4, a4), (q5, a5)]
      ⟨hxs_orig, ⟨hge99, hq1_2, hq1_pr, hq1_odd, ha1, hq2_le, hq2_2, hq2_pr, hq2_odd, ha2,
        hq3_le, hq3_2, hq3_pr, hq3_odd, ha3, hq4_le, hq4_2, hq4_pr, hq4_odd, ha4,
        hq5_le, hq5_2, hq5_pr, hq5_odd, ha5, trivial⟩, hys_len_orig⟩
      ⟨hprimes, hpair⟩ hlt hw hdef
  · have hq1_cases : q1 = 79 ∨ q1 = 83 ∨ q1 = 89 ∨ q1 = 97 := by
      have hq1_lt : q1 < 99 := lt_of_not_ge hge99
      have hq1_mod : q1 % 2 = 1 := Nat.odd_iff.1 hq1_odd
      interval_cases q1 <;> first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact absurd hq1_pr (by decide)
    have hn_eq : n = OddWeird470C349H1.uBase e5 e41 e43 e47 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
      simp only [n, OddWeird470C349H1.uBase, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ring
    have hlt' : OddWeird470C349H1.uBase e5 e41 e43 e47 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 < OddWeird470C349H1.NB := by
      rw [← hn_eq]; exact hlt
    have hw' : (OddWeird470C349H1.uBase e5 e41 e43 e47 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5).Weird := by
      rw [← hn_eq]; exact hw
    have hdef' : ∀ d ∈ (OddWeird470C349H1.uBase e5 e41 e43 e47 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5).properDivisors, d.Deficient := by
      rw [← hn_eq]; exact hdef
    rcases hq1_cases with rfl | rfl | rfl | rfl
    · have hq2_83 : 83 ≤ q2 := by
        have : q2 ≠ 81 := by intro h; subst h; exact absurd hq2_pr (by decide)
        have := Nat.odd_iff.1 hq2_odd; omega
      have hq3_89 : 89 ≤ q3 := by
        have h1 : q3 ≠ 85 := by intro h; subst h; exact absurd hq3_pr (by decide)
        have h2 : q3 ≠ 87 := by intro h; subst h; exact absurd hq3_pr (by decide)
        have := Nat.odd_iff.1 hq3_odd; omega
      have hq4_97 : 97 ≤ q4 := by
        have h1 : q4 ≠ 91 := by intro h; subst h; exact absurd hq4_pr (by decide)
        have h2 : q4 ≠ 93 := by intro h; subst h; exact absurd hq4_pr (by decide)
        have h3 : q4 ≠ 95 := by intro h; subst h; exact absurd hq4_pr (by decide)
        have := Nat.odd_iff.1 hq4_odd; omega
      have hq5_101 : 101 ≤ q5 := by
        have h1 : q5 ≠ 99 := by intro h; subst h; exact absurd hq5_pr (by decide)
        have := Nat.odd_iff.1 hq5_odd; omega
      have hnb_box : OddWeird470C349H1.uBase e5 e41 e43 e47 * 79 ^ a1 * 72370439 < OddWeird470C349H1.NB := by
        have h2 : 83 ≤ q2 ^ a2 := le_trans hq2_83 (Nat.le_self_pow (by omega) q2)
        have h3 : 89 ≤ q3 ^ a3 := le_trans hq3_89 (Nat.le_self_pow (by omega) q3)
        have h4 : 97 ≤ q4 ^ a4 := le_trans hq4_97 (Nat.le_self_pow (by omega) q4)
        have h5 : 101 ≤ q5 ^ a5 := le_trans hq5_101 (Nat.le_self_pow (by omega) q5)
        have hle : OddWeird470C349H1.uBase e5 e41 e43 e47 * 79 ^ a1 * 72370439 ≤
            OddWeird470C349H1.uBase e5 e41 e43 e47 * 79 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
          calc OddWeird470C349H1.uBase e5 e41 e43 e47 * 79 ^ a1 * 72370439
              = OddWeird470C349H1.uBase e5 e41 e43 e47 * 79 ^ a1 * 83 * 89 * 97 * 101 := by ring
            _ ≤ OddWeird470C349H1.uBase e5 e41 e43 e47 * 79 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by gcongr
        exact lt_of_le_of_lt hle hlt'
      have hchk := OddWeird470C349H1.runA_sound OddWeird470C349H1.c79_cover OddWeird470C349H1.c79_allChk
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he5 he41 he43 he47 ha1 hnb_box
      exact OddWeird470C349H1.solve_rem4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq2_83
        he5 he41 he43 he47 ha1 hq2_le hq2_pr hq2_odd ha2 hq3_le hq3_pr hq3_odd ha3 hq4_le hq4_pr hq4_odd ha4 hq5_le hq5_pr hq5_odd ha5
        hlt' hw' hdef' hchk
    · by_cases hq2_99 : 99 ≤ q2
      · have hxs83 : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
            [(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false), (47, 1, false), (83, 1, false)]
            ([(3, 2), (5, e5), (41, e41), (43, e43), (47, e47)] ++ [(83, a1)]) := by
          refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)))))
          · exact ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
          · exact ⟨by dsimp; decide, rfl, he5, fun h => by cases h⟩
          · exact ⟨by dsimp; decide, rfl, he41, fun h => by cases h⟩
          · exact ⟨by dsimp; decide, rfl, he43, fun h => by cases h⟩
          · exact ⟨by dsimp; decide, rfl, he47, fun h => by cases h⟩
          · exact ⟨by dsimp; decide, rfl, ha1, fun h => by cases h⟩
        have hpair83 : (∀ x ∈ ([(3, 2), (5, e5), (41, e41), (43, e43), (47, e47)] ++ [(83, a1)]) ++ [(q2, a2), (q3, a3), (q4, a4), (q5, a5)], x.1.Prime) ∧
            (([(3, 2), (5, e5), (41, e41), (43, e43), (47, e47)] ++ [(83, a1)]) ++ [(q2, a2), (q3, a3), (q4, a4), (q5, a5)]).Pairwise (fun (x y : ℕ × ℕ) => x.1 < y.1) := by
          simpa [List.append_assoc] using And.intro hprimes hpair
        have hn83 : ((([(3, 2), (5, e5), (41, e41), (43, e43), (47, e47)] ++ [(83, a1)]) ++ [(q2, a2), (q3, a3), (q4, a4), (q5, a5)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod = n := by
          simp [n]
        exact h83 ([(3, 2), (5, e5), (41, e41), (43, e43), (47, e47)] ++ [(83, a1)]) [(q2, a2), (q3, a3), (q4, a4), (q5, a5)]
          ⟨hxs83, ⟨hq2_99, hq2_2, hq2_pr, hq2_odd, ha2, hq3_le, hq3_2, hq3_pr, hq3_odd, ha3,
            hq4_le, hq4_2, hq4_pr, hq4_odd, ha4, hq5_le, hq5_2, hq5_pr, hq5_odd, ha5, trivial⟩, rfl⟩
          hpair83 (by rw [hn83]; exact hlt) (by rw [hn83]; exact hw) (by rw [hn83]; exact hdef)
      · have hq2_cases : q2 = 89 ∨ q2 = 97 := by
          have hq2_lt : q2 < 99 := lt_of_not_ge hq2_99
          have hq2_mod : q2 % 2 = 1 := Nat.odd_iff.1 hq2_odd
          interval_cases q2 <;> first
            | exact Or.inl rfl
            | exact Or.inr rfl
            | exact absurd hq2_pr (by decide)
        rcases hq2_cases with rfl | rfl
        · have hq3_97 : 97 ≤ q3 := by
            have h1 : q3 ≠ 91 := by intro h; subst h; exact absurd hq3_pr (by decide)
            have h2 : q3 ≠ 93 := by intro h; subst h; exact absurd hq3_pr (by decide)
            have h3 : q3 ≠ 95 := by intro h; subst h; exact absurd hq3_pr (by decide)
            have := Nat.odd_iff.1 hq3_odd; omega
          have hq4_101 : 101 ≤ q4 := by
            have h1 : q4 ≠ 99 := by intro h; subst h; exact absurd hq4_pr (by decide)
            have := Nat.odd_iff.1 hq4_odd; omega
          have hq5_103 : 103 ≤ q5 := by omega
          have hnb_box : OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 89 ^ a2 * 1009091 < OddWeird470C349H1.NB := by
            have h3 : 97 ≤ q3 ^ a3 := le_trans hq3_97 (Nat.le_self_pow (by omega) q3)
            have h4 : 101 ≤ q4 ^ a4 := le_trans hq4_101 (Nat.le_self_pow (by omega) q4)
            have h5 : 103 ≤ q5 ^ a5 := le_trans hq5_103 (Nat.le_self_pow (by omega) q5)
            have hle : OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 89 ^ a2 * 1009091 ≤
                OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 89 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
              calc OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 89 ^ a2 * 1009091
                  = OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 89 ^ a2 * 97 * 101 * 103 := by ring
                _ ≤ OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 89 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by gcongr
            exact lt_of_le_of_lt hle hlt'
          have hchk := OddWeird470C349H1.runB_sound OddWeird470C349H1.c83_89_cover OddWeird470C349H1.c83_89_allChk
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he5 he41 he43 he47 ha1 ha2 hnb_box
          exact OddWeird470C349H1.solve_rem3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq3_97
            he5 he41 he43 he47 ha1 ha2 hq3_le hq3_pr hq3_odd ha3 hq4_le hq4_pr hq4_odd ha4 hq5_le hq5_pr hq5_odd ha5
            hlt' hw' hdef' hchk
        · have hq3_101 : 101 ≤ q3 := by
            have h1 : q3 ≠ 99 := by intro h; subst h; exact absurd hq3_pr (by decide)
            have := Nat.odd_iff.1 hq3_odd; omega
          have hq4_103 : 103 ≤ q4 := by omega
          have hq5_107 : 107 ≤ q5 := by
            have h1 : q5 ≠ 105 := by intro h; subst h; exact absurd hq5_pr (by decide)
            have := Nat.odd_iff.1 hq5_odd; omega
          have hnb_box : OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 97 ^ a2 * 1113121 < OddWeird470C349H1.NB := by
            have h3 : 101 ≤ q3 ^ a3 := le_trans hq3_101 (Nat.le_self_pow (by omega) q3)
            have h4 : 103 ≤ q4 ^ a4 := le_trans hq4_103 (Nat.le_self_pow (by omega) q4)
            have h5 : 107 ≤ q5 ^ a5 := le_trans hq5_107 (Nat.le_self_pow (by omega) q5)
            have hle : OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 97 ^ a2 * 1113121 ≤
                OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 97 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
              calc OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 97 ^ a2 * 1113121
                  = OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 97 ^ a2 * 101 * 103 * 107 := by ring
                _ ≤ OddWeird470C349H1.uBase e5 e41 e43 e47 * 83 ^ a1 * 97 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by gcongr
            exact lt_of_le_of_lt hle hlt'
          have hchk := OddWeird470C349H1.runB_sound OddWeird470C349H1.c83_97_cover OddWeird470C349H1.c83_97_allChk
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he5 he41 he43 he47 ha1 ha2 hnb_box
          exact OddWeird470C349H1.solve_rem3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq3_101
            he5 he41 he43 he47 ha1 ha2 hq3_le hq3_pr hq3_odd ha3 hq4_le hq4_pr hq4_odd ha4 hq5_le hq5_pr hq5_odd ha5
            hlt' hw' hdef' hchk
    · have hq2_97 : 97 ≤ q2 := by
        have h1 : q2 ≠ 91 := by intro h; subst h; exact absurd hq2_pr (by decide)
        have h2 : q2 ≠ 93 := by intro h; subst h; exact absurd hq2_pr (by decide)
        have h3 : q2 ≠ 95 := by intro h; subst h; exact absurd hq2_pr (by decide)
        have := Nat.odd_iff.1 hq2_odd; omega
      have hq3_101 : 101 ≤ q3 := by
        have h1 : q3 ≠ 99 := by intro h; subst h; exact absurd hq3_pr (by decide)
        have := Nat.odd_iff.1 hq3_odd; omega
      have hq4_103 : 103 ≤ q4 := by omega
      have hq5_107 : 107 ≤ q5 := by
        have h1 : q5 ≠ 105 := by intro h; subst h; exact absurd hq5_pr (by decide)
        have := Nat.odd_iff.1 hq5_odd; omega
      have hnb_box : OddWeird470C349H1.uBase e5 e41 e43 e47 * 89 ^ a1 * 107972737 < OddWeird470C349H1.NB := by
        have h2 : 97 ≤ q2 ^ a2 := le_trans hq2_97 (Nat.le_self_pow (by omega) q2)
        have h3 : 101 ≤ q3 ^ a3 := le_trans hq3_101 (Nat.le_self_pow (by omega) q3)
        have h4 : 103 ≤ q4 ^ a4 := le_trans hq4_103 (Nat.le_self_pow (by omega) q4)
        have h5 : 107 ≤ q5 ^ a5 := le_trans hq5_107 (Nat.le_self_pow (by omega) q5)
        have hle : OddWeird470C349H1.uBase e5 e41 e43 e47 * 89 ^ a1 * 107972737 ≤
            OddWeird470C349H1.uBase e5 e41 e43 e47 * 89 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
          calc OddWeird470C349H1.uBase e5 e41 e43 e47 * 89 ^ a1 * 107972737
              = OddWeird470C349H1.uBase e5 e41 e43 e47 * 89 ^ a1 * 97 * 101 * 103 * 107 := by ring
            _ ≤ OddWeird470C349H1.uBase e5 e41 e43 e47 * 89 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by gcongr
        exact lt_of_le_of_lt hle hlt'
      have hchk := OddWeird470C349H1.runA_sound OddWeird470C349H1.c89_cover OddWeird470C349H1.c89_allChk
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he5 he41 he43 he47 ha1 hnb_box
      exact OddWeird470C349H1.solve_rem4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq2_97
        he5 he41 he43 he47 ha1 hq2_le hq2_pr hq2_odd ha2 hq3_le hq3_pr hq3_odd ha3 hq4_le hq4_pr hq4_odd ha4 hq5_le hq5_pr hq5_odd ha5
        hlt' hw' hdef' hchk
    · have hq2_101 : 101 ≤ q2 := by
        have h1 : q2 ≠ 99 := by intro h; subst h; exact absurd hq2_pr (by decide)
        have := Nat.odd_iff.1 hq2_odd; omega
      have hq3_103 : 103 ≤ q3 := by omega
      have hq4_107 : 107 ≤ q4 := by
        have h1 : q4 ≠ 105 := by intro h; subst h; exact absurd hq4_pr (by decide)
        have := Nat.odd_iff.1 hq4_odd; omega
      have hq5_109 : 109 ≤ q5 := by omega
      have hnb_box : OddWeird470C349H1.uBase e5 e41 e43 e47 * 97 ^ a1 * 121330189 < OddWeird470C349H1.NB := by
        have h2 : 101 ≤ q2 ^ a2 := le_trans hq2_101 (Nat.le_self_pow (by omega) q2)
        have h3 : 103 ≤ q3 ^ a3 := le_trans hq3_103 (Nat.le_self_pow (by omega) q3)
        have h4 : 107 ≤ q4 ^ a4 := le_trans hq4_107 (Nat.le_self_pow (by omega) q4)
        have h5 : 109 ≤ q5 ^ a5 := le_trans hq5_109 (Nat.le_self_pow (by omega) q5)
        have hle : OddWeird470C349H1.uBase e5 e41 e43 e47 * 97 ^ a1 * 121330189 ≤
            OddWeird470C349H1.uBase e5 e41 e43 e47 * 97 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
          calc OddWeird470C349H1.uBase e5 e41 e43 e47 * 97 ^ a1 * 121330189
              = OddWeird470C349H1.uBase e5 e41 e43 e47 * 97 ^ a1 * 101 * 103 * 107 * 109 := by ring
            _ ≤ OddWeird470C349H1.uBase e5 e41 e43 e47 * 97 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by gcongr
        exact lt_of_le_of_lt hle hlt'
      have hchk := OddWeird470C349H1.runA_sound OddWeird470C349H1.c97_cover OddWeird470C349H1.c97_allChk
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he5 he41 he43 he47 ha1 hnb_box
      exact OddWeird470C349H1.solve_rem4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq2_101
        he5 he41 he43 he47 ha1 hq2_le hq2_pr hq2_odd ha2 hq3_le hq3_pr hq3_odd ha3 hq4_le hq4_pr hq4_odd ha4 hq5_le hq5_pr hq5_odd ha5
        hlt' hw' hdef' hchk
