-- Credit: @longvvy
import OMAReductions.R_arxiv_2609_28509_R1

namespace OMA.P_arxiv_2609_28509_R1_H2

open OMA.S_arxiv_2609_28509
open OMA.R_arxiv_2609_28509_R1
open Filter Topology

/-! ### Finite q-binomial coefficients and Pascal identities -/

private lemma qPochhammer_one_zero (q : ℂ) : qPochhammer q 1 0 = 1 := by
  simp [qPochhammer]

private lemma qPochhammer_one_succ (q : ℂ) (n : ℕ) :
    qPochhammer q 1 (n + 1) = qPochhammer q 1 n * (1 - q ^ (n + 1)) := by
  simp [qPochhammer, Finset.prod_range_succ]

private lemma qPochhammer_one_succ_sub (q : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    qPochhammer q 1 m = qPochhammer q 1 (m - 1) * (1 - q ^ m) := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega]
  rw [qPochhammer_one_succ, show m - 1 + 1 = m by omega]

private noncomputable def qBinZ (q : ℂ) (n : ℕ) (k : ℤ) : ℂ :=
  if 0 ≤ k ∧ k ≤ (n : ℤ) then
    qPochhammer q 1 n / (qPochhammer q 1 k.toNat * qPochhammer q 1 (n - k.toNat))
  else 0

private lemma qBinZ_eq_zero_of_lt (q : ℂ) (n : ℕ) {k : ℤ} (hk : k < 0) :
    qBinZ q n k = 0 := by
  simp [qBinZ, hk.not_ge]

private lemma qBinZ_eq_zero_of_gt (q : ℂ) (n : ℕ) {k : ℤ} (hk : (n : ℤ) < k) :
    qBinZ q n k = 0 := by
  simp [qBinZ, hk.not_ge]

private lemma qBinZ_zero (q : ℂ) (n : ℕ) (hq : qPochhammer q 1 n ≠ 0) :
    qBinZ q n 0 = 1 := by
  simp [qBinZ, qPochhammer_one_zero, div_self hq]

private lemma qBinZ_self (q : ℂ) (n : ℕ) (hq : qPochhammer q 1 n ≠ 0) :
    qBinZ q n (n : ℤ) = 1 := by
  simp [qBinZ, qPochhammer_one_zero, div_self hq]

private lemma qPascal1 (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) (n : ℕ) (k : ℤ) :
    qBinZ q (n + 1) k = qBinZ q n k + q ^ ((n : ℤ) + 1 - k).toNat * qBinZ q n (k - 1) := by
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · rw [qBinZ_eq_zero_of_lt _ _ hk0, qBinZ_eq_zero_of_lt _ _ hk0,
      qBinZ_eq_zero_of_lt _ _ (by omega)]
    ring
  · rw [qBinZ_zero _ _ (hq (n + 1)), qBinZ_zero _ _ (hq n),
      qBinZ_eq_zero_of_lt _ _ (by omega)]
    ring
  · rcases lt_trichotomy k ((n : ℤ) + 1) with hk1 | hkn | hk1
    · have h1 : (0 : ℤ) ≤ k := hk0.le
      have h2 : k ≤ (n : ℤ) := by omega
      have h3 : (0 : ℤ) ≤ k - 1 := by omega
      have h4 : k - 1 ≤ (n : ℤ) := by omega
      have h5 : k ≤ ((n + 1 : ℕ) : ℤ) := by omega
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg h1).symm⟩
      have hm_ge : 1 ≤ m := by omega
      have hm_le : m ≤ n := by omega
      have hm1 : ((m : ℤ) - 1).toNat = m - 1 := by omega
      have hnm1 : n - (m - 1) = n + 1 - m := by omega
      have hexp : ((n : ℤ) + 1 - (m : ℤ)).toNat = n + 1 - m := by omega
      simp only [qBinZ, h1, h5, and_self, ↓reduceIte, h2, h3, h4, Int.toNat_natCast, hm1, hnm1,
        hexp]
      rw [qPochhammer_one_succ q n, qPochhammer_one_succ_sub q m hm_ge,
        qPochhammer_one_succ_sub q (n + 1 - m) (by omega),
        show n + 1 - m - 1 = n - m by omega]
      have d1 := hq n
      have d2 := hq (m - 1)
      have d3 := hq (n - m)
      have d4 : 1 - q ^ (n + 1 - m) ≠ 0 := by
        intro hz
        have := hq (n + 1 - m)
        rw [qPochhammer_one_succ_sub q (n + 1 - m) (by omega), hz, mul_zero] at this
        exact this rfl
      have d5 : 1 - q ^ m ≠ 0 := by
        intro hz
        have := hq m
        rw [qPochhammer_one_succ_sub q m hm_ge, hz, mul_zero] at this
        exact this rfl
      field_simp [d1, d2, d3, d4, d5]
      have hpow : q ^ (n + 1 - m) * q ^ m = q ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [sub_mul, one_mul, mul_comm (q ^ m), hpow]
      ring
    · subst hkn
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
        qBinZ_self _ _ (hq (n + 1)),
        qBinZ_eq_zero_of_gt _ _ (by omega),
        show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
        qBinZ_self _ _ (hq n)]
      simp
    · rw [qBinZ_eq_zero_of_gt _ _ (by omega),
        qBinZ_eq_zero_of_gt _ _ (by omega),
        qBinZ_eq_zero_of_gt _ _ (by omega)]
      ring

private lemma qPascal2 (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) (n : ℕ) (k : ℤ) :
    qBinZ q (n + 1) k = q ^ k.toNat * qBinZ q n k + qBinZ q n (k - 1) := by
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · rw [qBinZ_eq_zero_of_lt _ _ hk0, qBinZ_eq_zero_of_lt _ _ hk0,
      qBinZ_eq_zero_of_lt _ _ (by omega)]
    ring
  · rw [qBinZ_zero _ _ (hq (n + 1)), qBinZ_zero _ _ (hq n),
      qBinZ_eq_zero_of_lt _ _ (by omega)]
    simp
  · rcases lt_trichotomy k ((n : ℤ) + 1) with hk1 | hkn | hk1
    · have h1 : (0 : ℤ) ≤ k := hk0.le
      have h2 : k ≤ (n : ℤ) := by omega
      have h3 : (0 : ℤ) ≤ k - 1 := by omega
      have h4 : k - 1 ≤ (n : ℤ) := by omega
      have h5 : k ≤ ((n + 1 : ℕ) : ℤ) := by omega
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg h1).symm⟩
      have hm_ge : 1 ≤ m := by omega
      have hm_le : m ≤ n := by omega
      have hm1 : ((m : ℤ) - 1).toNat = m - 1 := by omega
      have hnm1 : n - (m - 1) = n + 1 - m := by omega
      simp only [qBinZ, h1, h5, and_self, ↓reduceIte, h2, h3, h4, Int.toNat_natCast, hm1, hnm1]
      rw [qPochhammer_one_succ q n, qPochhammer_one_succ_sub q m hm_ge,
        qPochhammer_one_succ_sub q (n + 1 - m) (by omega),
        show n + 1 - m - 1 = n - m by omega]
      have d1 := hq n
      have d2 := hq (m - 1)
      have d3 := hq (n - m)
      have d4 : 1 - q ^ (n + 1 - m) ≠ 0 := by
        intro hz
        have := hq (n + 1 - m)
        rw [qPochhammer_one_succ_sub q (n + 1 - m) (by omega), hz, mul_zero] at this
        exact this rfl
      have d5 : 1 - q ^ m ≠ 0 := by
        intro hz
        have := hq m
        rw [qPochhammer_one_succ_sub q m hm_ge, hz, mul_zero] at this
        exact this rfl
      field_simp [d1, d2, d3, d4, d5]
      rw [mul_sub, mul_one,
        show q ^ m * q ^ (n + 1 - m) = q ^ (n + 1) by rw [← pow_add]; congr 1; omega]
      ring
    · subst hkn
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
        qBinZ_self _ _ (hq (n + 1)),
        qBinZ_eq_zero_of_gt _ _ (by omega),
        show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
        qBinZ_self _ _ (hq n)]
      simp
    · rw [qBinZ_eq_zero_of_gt _ _ (by omega),
        qBinZ_eq_zero_of_gt _ _ (by omega),
        qBinZ_eq_zero_of_gt _ _ (by omega)]
      ring

/-! ### Finite second Rogers-Ramanujan sum E_N and its recurrence -/

private noncomputable def E (q : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), q ^ (k ^ 2 + k) * qBinZ q (N - k) k

private lemma E_zero (q : ℂ) : E q 0 = 1 := by
  simp [E, qBinZ, qPochhammer_one_zero]

private lemma E_one (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) : E q 1 = 1 := by
  simp only [E, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show (1 : ℕ) - 0 = 1 by rfl, show (1 : ℕ) - 1 = 0 by rfl, Nat.cast_zero,
    qBinZ_zero _ _ (hq 1), qBinZ_eq_zero_of_gt _ _ (by norm_num)]
  simp

private lemma E_recurrence (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) (n : ℕ) :
    E q (n + 2) = E q (n + 1) + q ^ (n + 2) * E q n := by
  unfold E
  rw [Finset.sum_range_succ, Nat.sub_self, qBinZ_eq_zero_of_gt _ _ (by omega), mul_zero, add_zero]
  rw [Finset.sum_range_succ', Nat.sub_zero, zero_pow (by norm_num), zero_add, pow_zero, one_mul,
    Nat.cast_zero, qBinZ_zero _ _ (hq (n + 2))]
  have hL : (∑ k ∈ Finset.range (n + 1),
      q ^ ((k + 1) ^ 2 + (k + 1)) * qBinZ q (n + 2 - (k + 1)) (k + 1 : ℕ)) =
      (∑ k ∈ Finset.range (n + 1),
        q ^ ((k + 1) ^ 2 + (k + 1)) * qBinZ q (n + 1 - (k + 1)) (k + 1 : ℕ)) +
      q ^ (n + 2) * ∑ k ∈ Finset.range (n + 1), q ^ (k ^ 2 + k) * qBinZ q (n - k) k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hsub : n + 2 - (k + 1) = (n + 1 - (k + 1)) + 1 := by omega
    rw [hsub, qPascal1 q hq (n + 1 - (k + 1)) ((k + 1 : ℕ) : ℤ)]
    have hkm : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    have hnk : n + 1 - (k + 1) = n - k := by omega
    rw [hkm, hnk]
    by_cases h2k : k ≤ n - k
    · have hexp : (((n - k : ℕ) : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)).toNat = n - 2 * k := by omega
      have h2kn : 2 * k ≤ n := by omega
      have hpow : q ^ ((k + 1) ^ 2 + (k + 1)) * q ^ (n - 2 * k) =
          q ^ (n + 2) * q ^ (k ^ 2 + k) := by
        rw [← pow_add, ← pow_add]
        congr 1
        zify [h2kn]
        ring
      rw [mul_add, hexp, ← mul_assoc, hpow]
      ring
    · have hgt : ((n - k : ℕ) : ℤ) < (k : ℤ) := by omega
      rw [qBinZ_eq_zero_of_gt _ _ hgt]
      ring
  rw [hL]
  symm
  rw [Finset.sum_range_succ', Nat.sub_zero, zero_pow (by norm_num), zero_add, pow_zero, one_mul,
    Nat.cast_zero, qBinZ_zero _ _ (hq (n + 1))]
  have hR : (∑ k ∈ Finset.range (n + 1),
      q ^ ((k + 1) ^ 2 + (k + 1)) * qBinZ q (n + 1 - (k + 1)) (k + 1 : ℕ)) =
      ∑ k ∈ Finset.range (n + 1), q ^ ((k + 1) ^ 2 + (k + 1)) * qBinZ q (n - k) (k + 1 : ℕ) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [show n + 1 - (k + 1) = n - k by omega]
  rw [hR]
  ring

/-! ### Schur's alternating theta polynomial T_N and its recurrence -/

private noncomputable def tTerm (q : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  (-1 : ℂ) ^ j.natAbs * q ^ (j * (5 * j + 3) / 2).toNat *
    qBinZ q (N + 1) (((N : ℤ) - 5 * j) / 2)

private lemma tTerm_eq_zero_of_abs_gt (q : ℂ) (N : ℕ) {j : ℤ}
    (hj : j < -(N : ℤ) ∨ (N : ℤ) < j) : tTerm q N j = 0 := by
  unfold tTerm
  rcases hj with hj | hj
  · have hgt : ((N + 1 : ℕ) : ℤ) < ((N : ℤ) - 5 * j) / 2 := by omega
    rw [qBinZ_eq_zero_of_gt _ _ hgt, mul_zero]
  · have hlt : ((N : ℤ) - 5 * j) / 2 < 0 := by omega
    rw [qBinZ_eq_zero_of_lt _ _ hlt, mul_zero]

private noncomputable def T (q : ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), tTerm q N j

private lemma T_eq_sum_Icc (q : ℂ) (N : ℕ) {a b : ℤ} (ha : a ≤ -(N : ℤ)) (hb : (N : ℤ) ≤ b) :
    T q N = ∑ j ∈ Finset.Icc a b, tTerm q N j := by
  unfold T
  apply Finset.sum_subset
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j _ hj
    rw [Finset.mem_Icc] at hj
    exact tTerm_eq_zero_of_abs_gt q N (by omega)

private lemma T_zero (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) : T q 0 = 1 := by
  simp [T, tTerm, qBinZ_zero _ _ (hq 1)]

private lemma T_one (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) : T q 1 = 1 := by
  unfold T
  have hIcc : Finset.Icc (-↑(1 : ℕ) : ℤ) ↑(1 : ℕ) = ({-1, 0, 1} : Finset ℤ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have t1 : tTerm q 1 (-1) = 0 := by
    unfold tTerm
    rw [show ((↑(1 : ℕ) : ℤ) - 5 * (-1)) / 2 = 3 by norm_num, qBinZ_eq_zero_of_gt _ _ (by omega),
      mul_zero]
  have t0 : tTerm q 1 0 = 1 := by
    unfold tTerm
    rw [show ((↑(1 : ℕ) : ℤ) - 5 * 0) / 2 = 0 by norm_num, qBinZ_zero _ _ (hq 2)]
    norm_num
  have t2 : tTerm q 1 1 = 0 := by
    unfold tTerm
    rw [show ((↑(1 : ℕ) : ℤ) - 5 * 1) / 2 = -2 by norm_num, qBinZ_eq_zero_of_lt _ _ (by omega),
      mul_zero]
  rw [t1, t0, t2]
  ring

private lemma sum_Icc_even_odd_sub (f : ℤ → ℂ) (M : ℕ) :
    ∑ j ∈ Finset.Icc (-(2 * (M : ℤ)) - 1) (2 * M), f j =
      ∑ r ∈ Finset.Icc (-(M : ℤ)) M, (f (2 * r) + f (2 * r - 1)) := by
  let s1 := (Finset.Icc (-(M : ℤ)) M).image (fun r : ℤ => 2 * r)
  let s2 := (Finset.Icc (-(M : ℤ)) M).image (fun r : ℤ => 2 * r - 1)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s1, s2, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨r1, _, rfl⟩
    rcases hx2 with ⟨r2, _, h⟩
    omega
  have hunion : s1 ∪ s2 = Finset.Icc (-(2 * (M : ℤ)) - 1) (2 * M) := by
    ext j
    simp only [s1, s2, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega
    · intro hj
      rcases Int.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
      · left; exact ⟨r, by omega, by omega⟩
      · right; exact ⟨r + 1, by omega, by omega⟩
  have hs1 : ∑ j ∈ s1, f j = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, f (2 * r) := by
    dsimp only [s1]
    exact Finset.sum_image (fun a _ b _ h => by omega)
  have hs2 : ∑ j ∈ s2, f j = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, f (2 * r - 1) := by
    dsimp only [s2]
    exact Finset.sum_image (fun a _ b _ h => by omega)
  rw [← hunion, Finset.sum_union hdisj, hs1, hs2, ← Finset.sum_add_distrib]

private lemma sum_Icc_even_odd_add (f : ℤ → ℂ) (M : ℕ) :
    ∑ j ∈ Finset.Icc (-(2 * (M : ℤ))) (2 * M + 1), f j =
      ∑ r ∈ Finset.Icc (-(M : ℤ)) M, (f (2 * r) + f (2 * r + 1)) := by
  let s1 := (Finset.Icc (-(M : ℤ)) M).image (fun r : ℤ => 2 * r)
  let s2 := (Finset.Icc (-(M : ℤ)) M).image (fun r : ℤ => 2 * r + 1)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s1, s2, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨r1, _, rfl⟩
    rcases hx2 with ⟨r2, _, h⟩
    omega
  have hunion : s1 ∪ s2 = Finset.Icc (-(2 * (M : ℤ))) (2 * M + 1) := by
    ext j
    simp only [s1, s2, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega
    · intro hj
      rcases Int.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
      · left; exact ⟨r, by omega, by omega⟩
      · right; exact ⟨r, by omega, by omega⟩
  have hs1 : ∑ j ∈ s1, f j = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, f (2 * r) := by
    dsimp only [s1]
    exact Finset.sum_image (fun a _ b _ h => by omega)
  have hs2 : ∑ j ∈ s2, f j = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, f (2 * r + 1) := by
    dsimp only [s2]
    exact Finset.sum_image (fun a _ b _ h => by omega)
  rw [← hunion, Finset.sum_union hdisj, hs1, hs2, ← Finset.sum_add_distrib]

private lemma neg_one_pow_even (r : ℤ) : (-1 : ℂ) ^ (2 * r).natAbs = 1 := by
  have h : Even (2 * r).natAbs := ⟨r.natAbs, by omega⟩
  exact h.neg_one_pow

private lemma neg_one_pow_odd_sub (r : ℤ) : (-1 : ℂ) ^ (2 * r - 1).natAbs = -1 := by
  have h : Odd (2 * r - 1).natAbs := ⟨(2 * r - 1).natAbs / 2, by omega⟩
  exact h.neg_one_pow

private lemma neg_one_pow_odd_add (r : ℤ) : (-1 : ℂ) ^ (2 * r + 1).natAbs = -1 := by
  have h : Odd (2 * r + 1).natAbs := ⟨(2 * r + 1).natAbs / 2, by omega⟩
  exact h.neg_one_pow

private lemma quad2_even_nonneg (r : ℤ) : 0 ≤ 10 * r ^ 2 + 3 * r := by
  have h : r ≤ -1 ∨ r = 0 ∨ 1 ≤ r := by omega
  rcases h with h | rfl | h
  · nlinarith
  · norm_num
  · nlinarith

private lemma quad2_odd_sub_nonneg (r : ℤ) : 0 ≤ 10 * r ^ 2 - 7 * r + 1 := by
  have h : r ≤ 0 ∨ 1 ≤ r := by omega
  rcases h with h | h <;> nlinarith

private lemma quad2_odd_add_nonneg (r : ℤ) : 0 ≤ 10 * r ^ 2 + 13 * r + 4 := by
  have h : r ≤ -1 ∨ r = 0 ∨ 1 ≤ r := by omega
  rcases h with h | rfl | h
  · nlinarith
  · norm_num
  · nlinarith

private lemma quad2_mid_even_nonneg (r : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ 10 * r ^ 2 - 2 * r + (m : ℤ) := by
  nlinarith [sq_nonneg (r - 1), sq_nonneg r, (by omega : (1 : ℤ) ≤ m)]

private lemma quad2_mid_odd_nonneg (r : ℤ) (m : ℕ) :
    0 ≤ 10 * r ^ 2 + 8 * r + (m : ℤ) + 2 := by
  nlinarith [sq_nonneg (2 * r + 1), sq_nonneg r, (by omega : (0 : ℤ) ≤ m)]

private lemma toNat_add_eq {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = c) :
    a.toNat + b.toNat = c.toNat := by omega

private lemma toNat_add_eq_nat_add {a b c : ℤ} {d : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b = (d : ℤ) + c) : a.toNat + b.toNat = d + c.toNat := by omega

private lemma tPair_even (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) (m : ℕ) (hm : 1 ≤ m) (r : ℤ) :
    tTerm q (2 * m) (2 * r) + tTerm q (2 * m) (2 * r - 1) =
      (tTerm q (2 * m - 1) (2 * r) + tTerm q (2 * m - 1) (2 * r - 1)) +
        q ^ (2 * m) * (tTerm q (2 * m - 2) (2 * r) + tTerm q (2 * m - 2) (2 * r - 1)) := by
  unfold tTerm
  have he1 : (2 * r) * (5 * (2 * r) + 3) / 2 = 10 * r ^ 2 + 3 * r := by
    have h : (2 * r) * (5 * (2 * r) + 3) = 2 * (10 * r ^ 2 + 3 * r) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have ho1 : (2 * r - 1) * (5 * (2 * r - 1) + 3) / 2 = 10 * r ^ 2 - 7 * r + 1 := by
    have h : (2 * r - 1) * (5 * (2 * r - 1) + 3) = 2 * (10 * r ^ 2 - 7 * r + 1) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hd_e0 : ((↑(2 * m) : ℤ) - 5 * (2 * r)) / 2 = (m : ℤ) - 5 * r := by
    have h : (↑(2 * m) : ℤ) - 5 * (2 * r) = 2 * ((m : ℤ) - 5 * r) := by push_cast; ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hd_o0 : ((↑(2 * m) : ℤ) - 5 * (2 * r - 1)) / 2 = (m : ℤ) - 5 * r + 2 := by
    have h : (↑(2 * m) : ℤ) - 5 * (2 * r - 1) = 2 * ((m : ℤ) - 5 * r + 2) + 1 := by
      push_cast; ring
    rw [h, Int.add_ediv_of_dvd_left (by use ((m : ℤ) - 5 * r + 2))]
    norm_num
  have hd_e1 : ((↑(2 * m - 1) : ℤ) - 5 * (2 * r)) / 2 = (m : ℤ) - 5 * r - 1 := by
    have h : (↑(2 * m - 1) : ℤ) - 5 * (2 * r) = 2 * ((m : ℤ) - 5 * r - 1) + 1 := by omega
    rw [h, Int.add_ediv_of_dvd_left (by use ((m : ℤ) - 5 * r - 1))]
    norm_num
  have hd_o1 : ((↑(2 * m - 1) : ℤ) - 5 * (2 * r - 1)) / 2 = (m : ℤ) - 5 * r + 2 := by
    have h : (↑(2 * m - 1) : ℤ) - 5 * (2 * r - 1) = 2 * ((m : ℤ) - 5 * r + 2) := by omega
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hd_e2 : ((↑(2 * m - 2) : ℤ) - 5 * (2 * r)) / 2 = (m : ℤ) - 5 * r - 1 := by
    have h : (↑(2 * m - 2) : ℤ) - 5 * (2 * r) = 2 * ((m : ℤ) - 5 * r - 1) := by omega
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hd_o2 : ((↑(2 * m - 2) : ℤ) - 5 * (2 * r - 1)) / 2 = (m : ℤ) - 5 * r + 1 := by
    have h : (↑(2 * m - 2) : ℤ) - 5 * (2 * r - 1) = 2 * ((m : ℤ) - 5 * r + 1) + 1 := by omega
    rw [h, Int.add_ediv_of_dvd_left (by use ((m : ℤ) - 5 * r + 1))]
    norm_num
  rw [he1, ho1, hd_e0, hd_o0, hd_e1, hd_o1, hd_e2, hd_o2,
    neg_one_pow_even, neg_one_pow_odd_sub]
  have h2m1 : 2 * m - 1 + 1 = 2 * m := by omega
  have h2m2 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
  rw [h2m1, h2m2]
  rw [qPascal2 q hq (2 * m) ((m : ℤ) - 5 * r),
    qPascal1 q hq (2 * m) ((m : ℤ) - 5 * r + 2)]
  rw [show ((m : ℤ) - 5 * r) - 1 = (m : ℤ) - 5 * r - 1 by ring]
  rw [show ((m : ℤ) - 5 * r + 2) - 1 = (m : ℤ) - 5 * r + 1 by ring]
  have hp1 : q ^ (10 * r ^ 2 + 3 * r).toNat * q ^ ((m : ℤ) - 5 * r).toNat *
      qBinZ q (2 * m) ((m : ℤ) - 5 * r) =
      q ^ (10 * r ^ 2 - 2 * r + m).toNat * qBinZ q (2 * m) ((m : ℤ) - 5 * r) := by
    by_cases hneg : (m : ℤ) - 5 * r < 0
    · rw [qBinZ_eq_zero_of_lt _ _ hneg]
      ring
    · have hexp : (10 * r ^ 2 + 3 * r).toNat + ((m : ℤ) - 5 * r).toNat =
          (10 * r ^ 2 - 2 * r + (m : ℤ)).toNat :=
        toNat_add_eq (quad2_even_nonneg r) (by omega) (by ring)
      rw [← pow_add, hexp]
  have hp2 : q ^ (10 * r ^ 2 - 7 * r + 1).toNat *
      q ^ ((↑(2 * m) : ℤ) + 1 - ((m : ℤ) - 5 * r + 2)).toNat *
      qBinZ q (2 * m) ((m : ℤ) - 5 * r + 1) =
      q ^ (10 * r ^ 2 - 2 * r + m).toNat * qBinZ q (2 * m) ((m : ℤ) - 5 * r + 1) := by
    by_cases hgt : (↑(2 * m) : ℤ) < (m : ℤ) - 5 * r + 1
    · rw [qBinZ_eq_zero_of_gt _ _ hgt]
      ring
    · have hexp : (10 * r ^ 2 - 7 * r + 1).toNat +
          ((↑(2 * m) : ℤ) + 1 - ((m : ℤ) - 5 * r + 2)).toNat =
          (10 * r ^ 2 - 2 * r + (m : ℤ)).toNat :=
        toNat_add_eq (quad2_odd_sub_nonneg r) (by omega) (by push_cast; ring)
      rw [← pow_add, hexp]
  have hdiff : qBinZ q (2 * m) ((m : ℤ) - 5 * r) - qBinZ q (2 * m) ((m : ℤ) - 5 * r + 1) =
      q ^ ((m : ℤ) + 5 * r).toNat * qBinZ q (2 * m - 1) ((m : ℤ) - 5 * r - 1) -
        q ^ ((m : ℤ) - 5 * r + 1).toNat * qBinZ q (2 * m - 1) ((m : ℤ) - 5 * r + 1) := by
    conv_lhs => rw [← h2m1]
    rw [qPascal1 q hq (2 * m - 1) ((m : ℤ) - 5 * r),
      qPascal2 q hq (2 * m - 1) ((m : ℤ) - 5 * r + 1)]
    have heq1 : ((↑(2 * m - 1) : ℤ) + 1 - ((m : ℤ) - 5 * r)).toNat = ((m : ℤ) + 5 * r).toNat := by
      congr 1; omega
    rw [heq1, show ((m : ℤ) - 5 * r) - 1 = (m : ℤ) - 5 * r - 1 by ring,
      show ((m : ℤ) - 5 * r + 1) - 1 = (m : ℤ) - 5 * r by ring]
    ring
  have hp3 : q ^ (10 * r ^ 2 - 2 * r + m).toNat * q ^ ((m : ℤ) + 5 * r).toNat *
      qBinZ q (2 * m - 1) ((m : ℤ) - 5 * r - 1) =
      q ^ (2 * m) * (q ^ (10 * r ^ 2 + 3 * r).toNat * qBinZ q (2 * m - 1) ((m : ℤ) - 5 * r - 1)) := by
    by_cases hgt : (↑(2 * m - 1) : ℤ) < (m : ℤ) - 5 * r - 1
    · rw [qBinZ_eq_zero_of_gt _ _ hgt]
      ring
    · have hexp : (10 * r ^ 2 - 2 * r + (m : ℤ)).toNat + ((m : ℤ) + 5 * r).toNat =
          2 * m + (10 * r ^ 2 + 3 * r).toNat :=
        toNat_add_eq_nat_add (quad2_mid_even_nonneg r m hm) (by omega) (quad2_even_nonneg r)
          (by push_cast; ring)
      rw [← pow_add, hexp, pow_add]
      ring
  have hp4 : q ^ (10 * r ^ 2 - 2 * r + m).toNat * q ^ ((m : ℤ) - 5 * r + 1).toNat *
      qBinZ q (2 * m - 1) ((m : ℤ) - 5 * r + 1) =
      q ^ (2 * m) * (q ^ (10 * r ^ 2 - 7 * r + 1).toNat *
        qBinZ q (2 * m - 1) ((m : ℤ) - 5 * r + 1)) := by
    by_cases hlt : (m : ℤ) - 5 * r + 1 < 0
    · rw [qBinZ_eq_zero_of_lt _ _ hlt]
      ring
    · have hexp : (10 * r ^ 2 - 2 * r + (m : ℤ)).toNat + ((m : ℤ) - 5 * r + 1).toNat =
          2 * m + (10 * r ^ 2 - 7 * r + 1).toNat :=
        toNat_add_eq_nat_add (quad2_mid_even_nonneg r m hm) (by omega) (quad2_odd_sub_nonneg r)
          (by push_cast; ring)
      rw [← pow_add, hexp, pow_add]
      ring
  have hLHS :
      1 * q ^ (10 * r ^ 2 + 3 * r).toNat *
          (q ^ ((m : ℤ) - 5 * r).toNat * qBinZ q (2 * m) ((m : ℤ) - 5 * r) +
            qBinZ q (2 * m) ((m : ℤ) - 5 * r - 1)) +
        (-1) * q ^ (10 * r ^ 2 - 7 * r + 1).toNat *
          (qBinZ q (2 * m) ((m : ℤ) - 5 * r + 2) +
            q ^ ((↑(2 * m) : ℤ) + 1 - ((m : ℤ) - 5 * r + 2)).toNat *
              qBinZ q (2 * m) ((m : ℤ) - 5 * r + 1)) =
      (1 * q ^ (10 * r ^ 2 + 3 * r).toNat * qBinZ q (2 * m) ((m : ℤ) - 5 * r - 1) +
        (-1) * q ^ (10 * r ^ 2 - 7 * r + 1).toNat * qBinZ q (2 * m) ((m : ℤ) - 5 * r + 2)) +
      q ^ (10 * r ^ 2 - 2 * r + m).toNat *
        (qBinZ q (2 * m) ((m : ℤ) - 5 * r) - qBinZ q (2 * m) ((m : ℤ) - 5 * r + 1)) := by
    simp only [one_mul, neg_mul, mul_add, ← mul_assoc]
    rw [hp1, hp2]
    ring
  rw [hLHS, hdiff, mul_sub, ← mul_assoc, ← mul_assoc, hp3, hp4]
  ring

private lemma tPair_odd (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) (m : ℕ) (hm : 1 ≤ m) (r : ℤ) :
    tTerm q (2 * m + 1) (2 * r) + tTerm q (2 * m + 1) (2 * r + 1) =
      (tTerm q (2 * m) (2 * r) + tTerm q (2 * m) (2 * r + 1)) +
        q ^ (2 * m + 1) * (tTerm q (2 * m - 1) (2 * r) + tTerm q (2 * m - 1) (2 * r + 1)) := by
  unfold tTerm
  have he1 : (2 * r) * (5 * (2 * r) + 3) / 2 = 10 * r ^ 2 + 3 * r := by
    have h : (2 * r) * (5 * (2 * r) + 3) = 2 * (10 * r ^ 2 + 3 * r) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have ho1 : (2 * r + 1) * (5 * (2 * r + 1) + 3) / 2 = 10 * r ^ 2 + 13 * r + 4 := by
    have h : (2 * r + 1) * (5 * (2 * r + 1) + 3) = 2 * (10 * r ^ 2 + 13 * r + 4) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hd_e0 : ((↑(2 * m + 1) : ℤ) - 5 * (2 * r)) / 2 = (m : ℤ) - 5 * r := by
    have h : (↑(2 * m + 1) : ℤ) - 5 * (2 * r) = 2 * ((m : ℤ) - 5 * r) + 1 := by push_cast; ring
    rw [h, Int.add_ediv_of_dvd_left (by use ((m : ℤ) - 5 * r))]
    norm_num
  have hd_o0 : ((↑(2 * m + 1) : ℤ) - 5 * (2 * r + 1)) / 2 = (m : ℤ) - 5 * r - 2 := by
    have h : (↑(2 * m + 1) : ℤ) - 5 * (2 * r + 1) = 2 * ((m : ℤ) - 5 * r - 2) := by push_cast; ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hd_e1 : ((↑(2 * m) : ℤ) - 5 * (2 * r)) / 2 = (m : ℤ) - 5 * r := by
    have h : (↑(2 * m) : ℤ) - 5 * (2 * r) = 2 * ((m : ℤ) - 5 * r) := by push_cast; ring
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hd_o1 : ((↑(2 * m) : ℤ) - 5 * (2 * r + 1)) / 2 = (m : ℤ) - 5 * r - 3 := by
    have h : (↑(2 * m) : ℤ) - 5 * (2 * r + 1) = 2 * ((m : ℤ) - 5 * r - 3) + 1 := by
      push_cast; ring
    rw [h, Int.add_ediv_of_dvd_left (by use ((m : ℤ) - 5 * r - 3))]
    norm_num
  have hd_e2 : ((↑(2 * m - 1) : ℤ) - 5 * (2 * r)) / 2 = (m : ℤ) - 5 * r - 1 := by
    have h : (↑(2 * m - 1) : ℤ) - 5 * (2 * r) = 2 * ((m : ℤ) - 5 * r - 1) + 1 := by omega
    rw [h, Int.add_ediv_of_dvd_left (by use ((m : ℤ) - 5 * r - 1))]
    norm_num
  have hd_o2 : ((↑(2 * m - 1) : ℤ) - 5 * (2 * r + 1)) / 2 = (m : ℤ) - 5 * r - 3 := by
    have h : (↑(2 * m - 1) : ℤ) - 5 * (2 * r + 1) = 2 * ((m : ℤ) - 5 * r - 3) := by omega
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [he1, ho1, hd_e0, hd_o0, hd_e1, hd_o1, hd_e2, hd_o2,
    neg_one_pow_even, neg_one_pow_odd_add]
  have h2m1 : 2 * m - 1 + 1 = 2 * m := by omega
  rw [show 2 * m + 1 + 1 = (2 * m + 1) + 1 by ring, h2m1]
  rw [qPascal1 q hq (2 * m + 1) ((m : ℤ) - 5 * r),
    qPascal2 q hq (2 * m + 1) ((m : ℤ) - 5 * r - 2)]
  rw [show ((m : ℤ) - 5 * r) - 1 = (m : ℤ) - 5 * r - 1 by ring]
  rw [show ((m : ℤ) - 5 * r - 2) - 1 = (m : ℤ) - 5 * r - 3 by ring]
  have hp1 : q ^ (10 * r ^ 2 + 3 * r).toNat *
      q ^ ((↑(2 * m + 1) : ℤ) + 1 - ((m : ℤ) - 5 * r)).toNat *
      qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 1) =
      q ^ (10 * r ^ 2 + 8 * r + m + 2).toNat * qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 1) := by
    by_cases hgt : (↑(2 * m + 1) : ℤ) < (m : ℤ) - 5 * r - 1
    · rw [qBinZ_eq_zero_of_gt _ _ hgt]
      ring
    · have hexp : (10 * r ^ 2 + 3 * r).toNat +
          ((↑(2 * m + 1) : ℤ) + 1 - ((m : ℤ) - 5 * r)).toNat =
          (10 * r ^ 2 + 8 * r + (m : ℤ) + 2).toNat :=
        toNat_add_eq (quad2_even_nonneg r) (by omega) (by push_cast; ring)
      rw [← pow_add, hexp]
  have hp2 : q ^ (10 * r ^ 2 + 13 * r + 4).toNat * q ^ ((m : ℤ) - 5 * r - 2).toNat *
      qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 2) =
      q ^ (10 * r ^ 2 + 8 * r + m + 2).toNat * qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 2) := by
    by_cases hneg : (m : ℤ) - 5 * r - 2 < 0
    · rw [qBinZ_eq_zero_of_lt _ _ hneg]
      ring
    · have hexp : (10 * r ^ 2 + 13 * r + 4).toNat + ((m : ℤ) - 5 * r - 2).toNat =
          (10 * r ^ 2 + 8 * r + (m : ℤ) + 2).toNat :=
        toNat_add_eq (quad2_odd_add_nonneg r) (by omega) (by ring)
      rw [← pow_add, hexp]
  have hdiff : qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 1) -
      qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 2) =
      q ^ ((m : ℤ) - 5 * r - 1).toNat * qBinZ q (2 * m) ((m : ℤ) - 5 * r - 1) -
        q ^ ((m : ℤ) + 5 * r + 3).toNat * qBinZ q (2 * m) ((m : ℤ) - 5 * r - 3) := by
    rw [qPascal2 q hq (2 * m) ((m : ℤ) - 5 * r - 1),
      qPascal1 q hq (2 * m) ((m : ℤ) - 5 * r - 2)]
    have heq1 : ((↑(2 * m) : ℤ) + 1 - ((m : ℤ) - 5 * r - 2)).toNat =
        ((m : ℤ) + 5 * r + 3).toNat := by
      congr 1; push_cast; ring
    rw [heq1, show ((m : ℤ) - 5 * r - 1) - 1 = (m : ℤ) - 5 * r - 2 by ring,
      show ((m : ℤ) - 5 * r - 2) - 1 = (m : ℤ) - 5 * r - 3 by ring]
    ring
  have hp3 : q ^ (10 * r ^ 2 + 8 * r + m + 2).toNat * q ^ ((m : ℤ) - 5 * r - 1).toNat *
      qBinZ q (2 * m) ((m : ℤ) - 5 * r - 1) =
      q ^ (2 * m + 1) * (q ^ (10 * r ^ 2 + 3 * r).toNat * qBinZ q (2 * m) ((m : ℤ) - 5 * r - 1)) := by
    by_cases hlt : (m : ℤ) - 5 * r - 1 < 0
    · rw [qBinZ_eq_zero_of_lt _ _ hlt]
      ring
    · have hexp : (10 * r ^ 2 + 8 * r + (m : ℤ) + 2).toNat + ((m : ℤ) - 5 * r - 1).toNat =
          (2 * m + 1) + (10 * r ^ 2 + 3 * r).toNat :=
        toNat_add_eq_nat_add (quad2_mid_odd_nonneg r m) (by omega) (quad2_even_nonneg r)
          (by push_cast; ring)
      rw [← pow_add, hexp, pow_add]
      ring
  have hp4 : q ^ (10 * r ^ 2 + 8 * r + m + 2).toNat * q ^ ((m : ℤ) + 5 * r + 3).toNat *
      qBinZ q (2 * m) ((m : ℤ) - 5 * r - 3) =
      q ^ (2 * m + 1) * (q ^ (10 * r ^ 2 + 13 * r + 4).toNat *
        qBinZ q (2 * m) ((m : ℤ) - 5 * r - 3)) := by
    by_cases hgt : (↑(2 * m) : ℤ) < (m : ℤ) - 5 * r - 3
    · rw [qBinZ_eq_zero_of_gt _ _ hgt]
      ring
    · have hexp : (10 * r ^ 2 + 8 * r + (m : ℤ) + 2).toNat + ((m : ℤ) + 5 * r + 3).toNat =
          (2 * m + 1) + (10 * r ^ 2 + 13 * r + 4).toNat :=
        toNat_add_eq_nat_add (quad2_mid_odd_nonneg r m) (by omega) (quad2_odd_add_nonneg r)
          (by push_cast; ring)
      rw [← pow_add, hexp, pow_add]
      ring
  have hLHS :
      1 * q ^ (10 * r ^ 2 + 3 * r).toNat *
          (qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r) +
            q ^ ((↑(2 * m + 1) : ℤ) + 1 - ((m : ℤ) - 5 * r)).toNat *
              qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 1)) +
        (-1) * q ^ (10 * r ^ 2 + 13 * r + 4).toNat *
          (q ^ ((m : ℤ) - 5 * r - 2).toNat * qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 2) +
            qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 3)) =
      (1 * q ^ (10 * r ^ 2 + 3 * r).toNat * qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r) +
        (-1) * q ^ (10 * r ^ 2 + 13 * r + 4).toNat * qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 3)) +
      q ^ (10 * r ^ 2 + 8 * r + m + 2).toNat *
        (qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 1) - qBinZ q (2 * m + 1) ((m : ℤ) - 5 * r - 2)) := by
    simp only [one_mul, neg_mul, mul_add, ← mul_assoc]
    rw [hp1, hp2]
    ring
  rw [hLHS, hdiff, mul_sub, ← mul_assoc, ← mul_assoc, hp3, hp4]
  ring

private lemma T_recurrence (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) (n : ℕ) :
    T q (n + 2) = T q (n + 1) + q ^ (n + 2) * T q n := by
  rcases Nat.even_or_odd (n + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_ge : 1 ≤ m := by omega
    have hm_eq : n + 2 = 2 * m := by omega
    have hm1 : n + 1 = 2 * m - 1 := by omega
    have hm2 : n = 2 * m - 2 := by omega
    rw [hm_eq, hm1, hm2]
    rw [T_eq_sum_Icc q (2 * m) (a := -(2 * (m : ℤ)) - 1) (b := 2 * m) (by omega) (by omega),
      T_eq_sum_Icc q (2 * m - 1) (a := -(2 * (m : ℤ)) - 1) (b := 2 * m) (by omega) (by omega),
      T_eq_sum_Icc q (2 * m - 2) (a := -(2 * (m : ℤ)) - 1) (b := 2 * m) (by omega) (by omega)]
    rw [sum_Icc_even_odd_sub, sum_Icc_even_odd_sub, sum_Icc_even_odd_sub, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    exact tPair_even q hq m hm_ge r
  · have hm_ge : 1 ≤ m := by omega
    have hm_eq : n + 2 = 2 * m + 1 := by omega
    have hm1 : n + 1 = 2 * m := by omega
    have hm2 : n = 2 * m - 1 := by omega
    rw [hm_eq, hm1, hm2]
    rw [T_eq_sum_Icc q (2 * m + 1) (a := -(2 * ((m + 1 : ℕ) : ℤ)))
        (b := 2 * ((m + 1 : ℕ) : ℤ) + 1) (by omega) (by omega),
      T_eq_sum_Icc q (2 * m) (a := -(2 * ((m + 1 : ℕ) : ℤ)))
        (b := 2 * ((m + 1 : ℕ) : ℤ) + 1) (by omega) (by omega),
      T_eq_sum_Icc q (2 * m - 1) (a := -(2 * ((m + 1 : ℕ) : ℤ)))
        (b := 2 * ((m + 1 : ℕ) : ℤ) + 1) (by omega) (by omega)]
    rw [sum_Icc_even_odd_add, sum_Icc_even_odd_add, sum_Icc_even_odd_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    exact tPair_odd q hq m hm_ge r

private lemma E_eq_T (q : ℂ) (hq : ∀ m, qPochhammer q 1 m ≠ 0) : ∀ N : ℕ, E q N = T q N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases N with _ | _ | n
    · rw [E_zero, T_zero q hq]
    · rw [E_one q hq, T_one q hq]
    · rw [E_recurrence q hq n, T_recurrence q hq n, ih (n + 1) (by omega), ih n (by omega)]

/-! ### Analytic limits on (0, 1) -/

private lemma qPochhammer_real_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    0 < ∏ j ∈ Finset.range n, (1 - x ^ (j + 1)) := by
  apply Finset.prod_pos
  intro j _
  have : x ^ (j + 1) < 1 := pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero j)
  linarith

private lemma qPochhammer_real_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    (∏ j ∈ Finset.range n, (1 - x ^ (j + 1))) ≤ 1 := by
  apply Finset.prod_le_one
  · intro j _
    have : x ^ (j + 1) < 1 := pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero j)
    linarith
  · intro j _
    have : 0 ≤ x ^ (j + 1) := pow_nonneg hx0.le _
    linarith

private lemma qPochhammer_ofReal (x : ℝ) (n : ℕ) :
    qPochhammer (x : ℂ) 1 n = ((∏ j ∈ Finset.range n, (1 - x ^ (j + 1)) : ℝ) : ℂ) := by
  simp [qPochhammer]

private lemma multipliable_real_euler {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Multipliable (fun n : ℕ => 1 - x ^ (n + 1)) := by
  rw [show (fun n : ℕ => 1 - x ^ (n + 1)) = fun n => 1 + (-x ^ (n + 1)) by funext n; ring]
  apply Real.multipliable_one_add_of_summable
  have hsum : Summable (fun n : ℕ => x ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hx0.le hx1)
  exact hsum.neg

private lemma multipliable_complex_euler {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Multipliable (fun n : ℕ => 1 - (x : ℂ) ^ (n + 1)) := by
  rw [show (fun n : ℕ => 1 - (x : ℂ) ^ (n + 1)) = fun n => 1 + (-(x : ℂ) ^ (n + 1)) by
    funext n; ring]
  apply multipliable_one_add_of_summable
  have hnorm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact hx1
  simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hnorm)

private lemma euler_real_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ∏' n : ℕ, (1 - x ^ (n + 1)) := by
  have hmulR := multipliable_real_euler hx0 hx1
  have hmulC := multipliable_complex_euler hx0 hx1
  have htendR := hmulR.tendsto_prod_tprod_nat
  have htendC := hmulC.tendsto_prod_tprod_nat
  have hofReal : Tendsto (fun n : ℕ => ((∏ j ∈ Finset.range n, (1 - x ^ (j + 1)) : ℝ) : ℂ))
      atTop (𝓝 ((∏' n : ℕ, (1 - x ^ (n + 1)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp htendR
  have heq : (fun n : ℕ => ((∏ j ∈ Finset.range n, (1 - x ^ (j + 1)) : ℝ) : ℂ)) =
      fun n : ℕ => ∏ j ∈ Finset.range n, (1 - (x : ℂ) ^ (j + 1)) := by
    funext n; push_cast; rfl
  rw [heq] at hofReal
  have hJ : ((∏' n : ℕ, (1 - x ^ (n + 1)) : ℝ) : ℂ) = ∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1)) :=
    tendsto_nhds_unique hofReal htendC
  have hnorm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact hx1
  have hne : (∏' n : ℕ, (1 - x ^ (n + 1)) : ℝ) ≠ 0 := by
    intro hz
    have := euler_ne_zero hnorm
    rw [← hJ, hz, Complex.ofReal_zero] at this
    exact this rfl
  have hnonneg : 0 ≤ ∏' n : ℕ, (1 - x ^ (n + 1)) := by
    apply ge_of_tendsto htendR
    filter_upwards with n
    exact (qPochhammer_real_pos hx0 hx1 n).le
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma euler_real_le_prod {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    ∏' j : ℕ, (1 - x ^ (j + 1)) ≤ ∏ j ∈ Finset.range n, (1 - x ^ (j + 1)) := by
  have htend := (multipliable_real_euler hx0 hx1).tendsto_prod_tprod_nat
  apply le_of_tendsto htend
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  have hsplit : Finset.range m = Finset.range n ∪ Finset.Ico n m := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have htail : ∏ j ∈ Finset.Ico n m, (1 - x ^ (j + 1)) ≤ 1 := by
    apply Finset.prod_le_one
    · intro j _
      have : x ^ (j + 1) < 1 := pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero j)
      linarith
    · intro j _
      have : 0 ≤ x ^ (j + 1) := pow_nonneg hx0.le _
      linarith
  exact mul_le_of_le_one_right (qPochhammer_real_pos hx0 hx1 n).le htail

private lemma norm_qBinZ_le_inv_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) (k : ℤ) :
    ‖qBinZ (x : ℂ) n k‖ ≤ 1 / (∏' j : ℕ, (1 - x ^ (j + 1))) ^ 2 := by
  set J := ∏' j : ℕ, (1 - x ^ (j + 1))
  have hJ : 0 < J := euler_real_pos hx0 hx1
  by_cases hk : 0 ≤ k ∧ k ≤ (n : ℤ)
  · simp only [qBinZ, hk, and_self, ↓reduceIte, qPochhammer_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (qPochhammer_real_pos hx0 hx1 n).le
        (mul_pos (qPochhammer_real_pos hx0 hx1 k.toNat)
          (qPochhammer_real_pos hx0 hx1 (n - k.toNat))).le)]
    apply div_le_div₀ (by positivity) (qPochhammer_real_le_one hx0 hx1 n) (by positivity)
    rw [sq]
    exact mul_le_mul (euler_real_le_prod hx0 hx1 k.toNat)
      (euler_real_le_prod hx0 hx1 (n - k.toNat)) hJ.le
      (qPochhammer_real_pos hx0 hx1 k.toNat).le
  · simp only [qBinZ, hk, ↓reduceIte, norm_zero]
    positivity

private lemma norm_qBinZ_le_left {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (N k : ℕ) :
    ‖qBinZ (x : ℂ) (N - k) (k : ℤ)‖ ≤
      1 / ((1 - x) ^ k * ∏' j : ℕ, (1 - x ^ (j + 1))) := by
  set J := ∏' j : ℕ, (1 - x ^ (j + 1))
  have hJ : 0 < J := euler_real_pos hx0 hx1
  have hcx : 0 < 1 - x := by linarith
  by_cases hk : (k : ℤ) ≤ ((N - k : ℕ) : ℤ)
  · have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [qBinZ, hk0, hk, and_self, ↓reduceIte, Int.toNat_natCast, qPochhammer_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (qPochhammer_real_pos hx0 hx1 (N - k)).le
        (mul_pos (qPochhammer_real_pos hx0 hx1 k)
          (qPochhammer_real_pos hx0 hx1 (N - k - k))).le)]
    apply div_le_div₀ (by positivity) (qPochhammer_real_le_one hx0 hx1 (N - k)) (by positivity)
    have hnorm : ‖(x : ℂ)‖ ≤ x := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hPk : (1 - x) ^ k ≤ ∏ j ∈ Finset.range k, (1 - x ^ (j + 1)) := by
      have hge := norm_qPochhammer_ge hnorm hx1 one_pos k
      rw [qPochhammer_ofReal, Complex.norm_real, Real.norm_of_nonneg
        (qPochhammer_real_pos hx0 hx1 k).le] at hge
      exact hge
    exact mul_le_mul hPk (euler_real_le_prod hx0 hx1 (N - k - k)) hJ.le
      (qPochhammer_real_pos hx0 hx1 k).le
  · have hnot : ¬ ((0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ ((N - k : ℕ) : ℤ)) := by omega
    simp only [qBinZ, hnot, ↓reduceIte, norm_zero]
    positivity

private lemma E_eq_tsum (q : ℂ) (N : ℕ) :
    E q N = ∑' k : ℕ, q ^ (k ^ 2 + k) * qBinZ q (N - k) (k : ℤ) := by
  symm
  apply tsum_eq_sum
  intro k hk
  rw [Finset.mem_range] at hk
  have hgt : ((N - k : ℕ) : ℤ) < (k : ℤ) := by omega
  rw [qBinZ_eq_zero_of_gt _ _ hgt, mul_zero]

private lemma T_eq_tsum (q : ℂ) (N : ℕ) : T q N = ∑' j : ℤ, tTerm q N j := by
  symm
  apply tsum_eq_sum
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact tTerm_eq_zero_of_abs_gt q N (by omega)

private lemma natAbs_le_pent2 (j : ℤ) : j.natAbs ≤ (j * (5 * j + 3) / 2).toNat := by
  rcases le_or_gt 0 j with hj | hj
  · rcases eq_or_lt_of_le hj with rfl | hjpos
    · norm_num
    · have h2 : 2 * j ≤ j * (5 * j + 3) := by nlinarith
      have hdiv : j ≤ j * (5 * j + 3) / 2 := by omega
      omega
  · have h2 : 2 * (-j) ≤ j * (5 * j + 3) := by nlinarith
    have hdiv : -j ≤ j * (5 * j + 3) / 2 := by omega
    omega

private lemma summable_pent2_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (c : ℝ) :
    Summable (fun j : ℤ => x ^ (j * (5 * j + 3) / 2).toNat * c) := by
  have hnat : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one hx0.le hx1
  have hint : Summable (fun j : ℤ => x ^ j.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa using hnat
    · simpa using hnat
  have hpent : Summable (fun j : ℤ => x ^ (j * (5 * j + 3) / 2).toNat) := by
    refine Summable.of_nonneg_of_le (fun _ => pow_nonneg hx0.le _) (fun j => ?_) hint
    exact pow_le_pow_of_le_one hx0.le hx1.le (natAbs_le_pent2 j)
  exact hpent.mul_right c

private lemma tendsto_qPochhammer_complex {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => qPochhammer (x : ℂ) 1 n) atTop
      (𝓝 (∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1)))) := by
  have h := (multipliable_complex_euler hx0 hx1).tendsto_prod_tprod_nat
  simpa [qPochhammer] using h

private lemma solved_H2 : H2 := by
  intro x hx0 hx1
  set q : ℂ := (x : ℂ)
  set J : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
  set JR : ℝ := ∏' n : ℕ, (1 - x ^ (n + 1))
  have hnorm : ‖q‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact hx1
  have hq_ne : ∀ m, qPochhammer q 1 m ≠ 0 := fun m =>
    qPochhammer_ne_zero (le_refl ‖q‖) hnorm one_pos m
  have hJ_ne : J ≠ 0 := euler_ne_zero hnorm
  have hJR_pos : 0 < JR := euler_real_pos hx0 hx1
  have hP_tend : Tendsto (fun n : ℕ => qPochhammer q 1 n) atTop (𝓝 J) :=
    tendsto_qPochhammer_complex hx0 hx1
  have hE_tend : Tendsto (fun N : ℕ => E q N) atTop (𝓝 (rogersRamanujan q 1)) := by
    simp_rw [E_eq_tsum]
    have hrw : rogersRamanujan q 1 = ∑' k : ℕ, q ^ (k ^ 2 + k) / qPochhammer q 1 k := by
      unfold rogersRamanujan
      apply tsum_congr
      intro k
      simp
    rw [hrw]
    refine tendsto_tsum_of_dominated_convergence
      ((summable_majorant hx0 hx1).div_const JR) ?_ ?_
    · intro k
      have hev : ∀ᶠ N : ℕ in atTop, q ^ (k ^ 2 + k) * qBinZ q (N - k) (k : ℤ) =
          q ^ (k ^ 2 + k) * (qPochhammer q 1 (N - k) /
            (qPochhammer q 1 k * qPochhammer q 1 (N - k - k))) := by
        filter_upwards [Filter.eventually_ge_atTop (2 * k)] with N hN
        have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
        have hkn : (k : ℤ) ≤ ((N - k : ℕ) : ℤ) := by omega
        simp [qBinZ, hk0, hkn]
      have ht1 : Tendsto (fun N : ℕ => N - k) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b + k, fun N hN => by omega⟩
      have ht2 : Tendsto (fun N : ℕ => N - k - k) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b + 2 * k, fun N hN => by omega⟩
      have hbin : Tendsto (fun N : ℕ =>
          q ^ (k ^ 2 + k) * (qPochhammer q 1 (N - k) /
            (qPochhammer q 1 k * qPochhammer q 1 (N - k - k)))) atTop
          (𝓝 (q ^ (k ^ 2 + k) / qPochhammer q 1 k)) := by
        have hdiv : Tendsto (fun N : ℕ =>
            qPochhammer q 1 (N - k) / (qPochhammer q 1 k * qPochhammer q 1 (N - k - k)))
            atTop (𝓝 (J / (qPochhammer q 1 k * J))) :=
          (hP_tend.comp ht1).div ((tendsto_const_nhds).mul (hP_tend.comp ht2))
            (mul_ne_zero (hq_ne k) hJ_ne)
        have hlim : q ^ (k ^ 2 + k) * (J / (qPochhammer q 1 k * J)) =
            q ^ (k ^ 2 + k) / qPochhammer q 1 k := by
          field_simp [hJ_ne, hq_ne k]
        rw [← hlim]
        exact tendsto_const_nhds.mul hdiv
      exact hbin.congr' (hev.mono fun _ h => h.symm)
    · filter_upwards with N k
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      have hle := norm_qBinZ_le_left hx0 hx1 N k
      have hpow_le : x ^ (k ^ 2 + k) ≤ x ^ (k ^ 2) :=
        pow_le_pow_of_le_one hx0.le hx1.le (Nat.le_add_right _ _)
      calc x ^ (k ^ 2 + k) * ‖qBinZ q (N - k) (k : ℤ)‖
          ≤ x ^ (k ^ 2) * (1 / ((1 - x) ^ k * JR)) :=
            mul_le_mul hpow_le hle (norm_nonneg _) (pow_nonneg hx0.le _)
        _ = x ^ (k ^ 2) / (1 - x) ^ k / JR := by ring
  have hT_tend : Tendsto (fun N : ℕ => T q N) atTop
      (𝓝 (∑' j : ℤ, (-1 : ℂ) ^ j.natAbs * q ^ (j * (5 * j + 3) / 2).toNat * (1 / J))) := by
    simp_rw [T_eq_tsum]
    refine tendsto_tsum_of_dominated_convergence
      (summable_pent2_bound hx0 hx1 (1 / JR ^ 2)) ?_ ?_
    · intro j
      have hev : ∀ᶠ N : ℕ in atTop, tTerm q N j =
          (-1 : ℂ) ^ j.natAbs * q ^ (j * (5 * j + 3) / 2).toNat *
            (qPochhammer q 1 (N + 1) / (qPochhammer q 1 (((N : ℤ) - 5 * j) / 2).toNat *
              qPochhammer q 1 (N + 1 - (((N : ℤ) - 5 * j) / 2).toNat))) := by
        filter_upwards [Filter.eventually_ge_atTop (5 * j.natAbs + 5)] with N hN
        have h0 : 0 ≤ ((N : ℤ) - 5 * j) / 2 := by omega
        have hNle : ¬ ((N : ℤ) + 1 < ((N : ℤ) - 5 * j) / 2) := by omega
        simp [tTerm, qBinZ, h0, hNle]
      have ht0 : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
      have ht1 : Tendsto (fun N : ℕ => (((N : ℤ) - 5 * j) / 2).toNat) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨2 * b + 5 * j.natAbs + 2, fun N hN => by omega⟩
      have ht2 : Tendsto (fun N : ℕ => N + 1 - (((N : ℤ) - 5 * j) / 2).toNat) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨2 * b + 5 * j.natAbs + 2, fun N hN => by omega⟩
      have hdiv : Tendsto (fun N : ℕ =>
          qPochhammer q 1 (N + 1) / (qPochhammer q 1 (((N : ℤ) - 5 * j) / 2).toNat *
            qPochhammer q 1 (N + 1 - (((N : ℤ) - 5 * j) / 2).toNat)))
          atTop (𝓝 (J / (J * J))) :=
        (hP_tend.comp ht0).div ((hP_tend.comp ht1).mul (hP_tend.comp ht2)) (mul_ne_zero hJ_ne hJ_ne)
      have hJJ : J / (J * J) = 1 / J := by field_simp [hJ_ne]
      rw [hJJ] at hdiv
      exact (tendsto_const_nhds.mul hdiv).congr' (hev.mono fun _ h => h.symm)
    · filter_upwards with N j
      unfold tTerm
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact mul_le_mul_of_nonneg_left (norm_qBinZ_le_inv_sq hx0 hx1 (N + 1) _) (pow_nonneg hx0.le _)
  have hEeqT : (fun N : ℕ => E q N) = fun N : ℕ => T q N := funext (E_eq_T q hq_ne)
  rw [hEeqT] at hE_tend
  have hEq : rogersRamanujan q 1 =
      ∑' j : ℤ, (-1 : ℂ) ^ j.natAbs * q ^ (j * (5 * j + 3) / 2).toNat * (1 / J) :=
    tendsto_nhds_unique hE_tend hT_tend
  rw [tsum_mul_right] at hEq
  have hmulJ : J * rogersRamanujan q 1 =
      ∑' j : ℤ, (-1 : ℂ) ^ j.natAbs * q ^ (j * (5 * j + 3) / 2).toNat := by
    rw [hEq]
    field_simp [hJ_ne]
  rw [hmulJ, ← Equiv.tsum_eq (Equiv.neg ℤ)]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply, Int.natAbs_neg]
  congr 2
  ring_nf

end OMA.P_arxiv_2609_28509_R1_H2

theorem OMA.solution : OMA.R_arxiv_2609_28509_R1.H2 := OMA.P_arxiv_2609_28509_R1_H2.solved_H2
