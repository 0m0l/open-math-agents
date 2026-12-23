import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
# Odd primitive abundant numbers below 10^21 with 10 prime factors, 3 || n, 5,7 \nmid n, 11 | n

For any odd primitive abundant `n < 10^21` with `n.primeFactors.card = 10`, `3 || n`, `5 \nmid n`,
`7 \nmid n`, and `11 | n`, let `E = sigma 1 n - 2 * n`. Since `3 || n` and `n` is odd, `4 | sigma 1 n`
and `2 * n ≡ 2 [MOD 4]`, so `E ≡ 2 [MOD 4]` and `0 < E < n`.

We split into two cases:
1. Small excess `E < 39`: a kernel-verified branch-and-bound search combining size, abundancy,
   primitivity, a 39-bit prefix divisor subset-sum bitmask, and the residue obstruction
   `sigma 1 b | 2 * b * r + E` proves every surviving branch already has `E` as a subset sum of
   proper divisors of `n`.
2. Large excess `39 ≤ E`: abundancy forces the first five primes after `3` to be one of seven
   explicit tuples and forces the eighth prime after `3` to be `< 700`. Kernel-verified bitmask and
   greedy interval checks establish subset-sum coverage `[39, sigma 1 b0 - b0 - 39]` for all seven
   6-prime bases `b0` and `[175, 875]` for all 35 five-prime subproducts `b0 / p`. Coprime and
   same-prime interval lifting extend coverage to `m = n / p9 ^ e9`, and a two-case argument using
   `p9 < 10^10 < m / 10` and the deficiency of `m` covers `[39, sigma 1 m]`, which contains `E`.
-/

namespace OMA.Erdos470Card10ThreeEleven

open Finset ArithmeticFunction

private def LIMIT : ℕ := 10 ^ 21

/- Section 1: Elementary sigma, subset-sum coverage, bitmask soundness, and interval lifting -/

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    pow_zero] at h
  omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ a) * (p - 1) < p ^ a * p := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (a + 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [hp1, pow_succ] at h
  omega

private lemma sigma_eq_properSum_add_self (n : ℕ) :
    sigma 1 n = n.properDivisors.sum id + n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private lemma pseudoOfExcess {n E : ℕ} (hn : 0 < n)
    {s : Finset ℕ} (hsub : s ⊆ n.properDivisors)
    (hsum : s.sum id = E) (hsig : sigma 1 n = 2 * n + E) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  rw [sigma_eq_properSum_add_self] at hsig
  change s.sum (fun d : ℕ => d) = E at hsum
  change n.properDivisors.sum (fun d : ℕ => d) + n = 2 * n + E at hsig
  omega

private lemma pseudoOfDivisorsSubset {n E : ℕ} (hn : 0 < n) (hEn : E < n)
    {s : Finset ℕ} (hsub : s ⊆ n.divisors)
    (hsum : s.sum id = E) (hsig : sigma 1 n = 2 * n + E) : n.Pseudoperfect := by
  have hprop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem := hsub hd
    rw [Nat.mem_divisors] at hmem
    refine Nat.mem_properDivisors.mpr ⟨hmem.1, ?_⟩
    have hle : d ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  exact pseudoOfExcess hn hprop hsum hsig

private def Covers (S : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ U → ∃ T ⊆ S, T.sum id = x

private lemma covers_mono {S S' : Finset ℕ} {L U : ℕ} (hsub : S ⊆ S')
    (h : Covers S L U) : Covers S' L U := fun x hx1 hx2 => by
  obtain ⟨T, hTS, hsum⟩ := h x hx1 hx2
  exact ⟨T, hTS.trans hsub, hsum⟩

private lemma covers_subinterval {S : Finset ℕ} {L U L' U' : ℕ}
    (hL : L ≤ L') (hU : U' ≤ U) (h : Covers S L U) : Covers S L' U' :=
  fun x hx1 hx2 => h x (hL.trans hx1) (hx2.trans hU)

private lemma covers_union {S : Finset ℕ} {L1 U1 L2 U2 : ℕ}
    (h1 : Covers S L1 U1) (h2 : Covers S L2 U2) (hov : L2 ≤ U1 + 1) :
    Covers S L1 U2 := fun x hx1 hx2 => by
  by_cases hle : x ≤ U1
  · exact h1 x hx1 hle
  · exact h2 x (by omega) hx2

private lemma covers_insert {S : Finset ℕ} {L U a : ℕ}
    (h : Covers S L U) (ha : a ∉ S) (hgap : L + a ≤ U + 1) :
    Covers (insert a S) L (U + a) := by
  intro x hx1 hx2
  by_cases hle : x ≤ U
  · obtain ⟨T, hTS, hsum⟩ := h x hx1 hle
    exact ⟨T, hTS.trans (Finset.subset_insert a S), hsum⟩
  · obtain ⟨T, hTS, hsum⟩ := h (x - a) (by omega) (by omega)
    have haT : a ∉ T := fun hm => ha (hTS hm)
    refine ⟨insert a T, Finset.insert_subset_insert a hTS, ?_⟩
    rw [Finset.sum_insert haT, hsum]
    simp only [id_eq]
    omega

private lemma covers_symm {S : Finset ℕ} {L U : ℕ}
    (h : Covers S L U) (hmid : S.sum id ≤ 2 * U + 1) :
    Covers S L (S.sum id - L) := by
  intro x hx1 hx2
  by_cases hle : x ≤ U
  · exact h x hx1 hle
  · obtain ⟨T, hTS, hsum⟩ := h (S.sum id - x) (by omega) (by omega)
    refine ⟨S \ T, Finset.sdiff_subset, ?_⟩
    have hle : x ≤ S.sum id := by omega
    have hdiff := Finset.sum_sdiff (f := id) hTS
    change (S \ T).sum id + T.sum id = S.sum id at hdiff
    omega

private lemma covers_scale_union {S1 S2 : Finset ℕ} {L1 U1 L2 U2 q : ℕ}
    (hdisj : Disjoint S1 (S2.image (q * ·)))
    (h1 : Covers S1 L1 U1) (h2 : Covers S2 L2 U2)
    (hq : 0 < q) (hstep : L1 + q ≤ U1 + 1) (hLU2 : L2 ≤ U2) :
    Covers (S1 ∪ S2.image (q * ·)) (L1 + q * L2) (U1 + q * U2) := by
  intro x hx1 hx2
  have hdiv_le : L2 ≤ (x - L1) / q :=
    (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)
  let z := min U2 ((x - L1) / q)
  have hzL : L2 ≤ z := le_min hLU2 hdiv_le
  have hzU : z ≤ U2 := min_le_left _ _
  have hqz_le : q * z ≤ x - L1 := by
    have h1' : z ≤ (x - L1) / q := min_le_right _ _
    have h2' := Nat.mul_le_mul_left q h1'
    exact h2'.trans (Nat.mul_div_le (x - L1) q)
  let y := x - q * z
  have hyL : L1 ≤ y := by omega
  have hyU : y ≤ U1 := by
    by_cases hmin : U2 ≤ (x - L1) / q
    · have hz_eq : z = U2 := min_eq_left hmin
      dsimp only [y]; rw [hz_eq]; omega
    · have hz_eq : z = (x - L1) / q := min_eq_right (by omega)
      have hrem : x - L1 < q * (z + 1) := by
        rw [hz_eq]
        exact Nat.lt_mul_div_succ (x - L1) hq
      dsimp only [y]
      rw [mul_add, mul_one] at hrem
      omega
  obtain ⟨T1, hT1, hs1⟩ := h1 y hyL hyU
  obtain ⟨T2, hT2, hs2⟩ := h2 z hzL hzU
  have hdisjT : Disjoint T1 (T2.image (q * ·)) :=
    Disjoint.mono hT1 (Finset.image_subset_image hT2) hdisj
  refine ⟨T1 ∪ T2.image (q * ·), Finset.union_subset_union hT1 (Finset.image_subset_image hT2), ?_⟩
  rw [Finset.sum_union hdisjT, hs1,
      Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hq hab)]
  have hsc : ∑ a ∈ T2, id (q * a) = q * T2.sum id := by
    rw [Finset.mul_sum]; simp only [id_eq]
  rw [hsc, hs2]
  omega

private lemma properDivisors_mul_prime_coprime {A q : ℕ} (hq : q.Prime) (hcop : A.Coprime q) :
    (A * q).properDivisors =
      insert A (A.properDivisors ∪ A.properDivisors.image (q * ·)) := by
  by_cases hA0 : A = 0
  · subst hA0; exact absurd (by simpa using hcop) hq.ne_one
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, hlt⟩
    by_cases hqd : q ∣ d
    · obtain ⟨e, rfl⟩ := hqd
      right; right
      have heA : e ∣ A := by
        have h1 : q * e ∣ q * A := by rw [mul_comm q A]; exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h1
      have helt : e < A := by
        have : q * e < q * A := by rw [mul_comm q A]; exact hlt
        exact Nat.lt_of_mul_lt_mul_left this
      exact ⟨e, ⟨heA, helt⟩, rfl⟩
    · have hdA : d ∣ A := ((hq.coprime_iff_not_dvd.mpr hqd).symm).dvd_of_dvd_mul_right hdvd
      have hdle : d ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hdA
      rcases eq_or_lt_of_le hdle with rfl | hdlt
      · left; rfl
      · right; left; exact ⟨hdA, hdlt⟩
  · rintro (rfl | ⟨hdA, hdlt⟩ | ⟨e, ⟨heA, helt⟩, rfl⟩)
    · exact ⟨dvd_mul_right d q, lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hA0) hq.one_lt⟩
    · exact ⟨dvd_mul_of_dvd_left hdA q,
        lt_of_lt_of_le hdlt (Nat.le_mul_of_pos_right A hq.pos)⟩
    · exact ⟨by rw [mul_comm A q]; exact Nat.mul_dvd_mul_left q heA,
        by rw [mul_comm A q]; exact Nat.mul_lt_mul_of_pos_left helt hq.pos⟩

private lemma properDivisors_mul_prime_pow {W q v : ℕ} (hW0 : W ≠ 0) (hq : q.Prime)
    (_hcop : W.Coprime q) (hv : 1 ≤ v) :
    (W * q ^ (v + 1)).properDivisors =
      W.divisors ∪ (W * q ^ v).properDivisors.image (q * ·) := by
  ext d
  simp only [Nat.mem_properDivisors, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, hlt⟩
    by_cases hqd : q ∣ d
    · obtain ⟨e, rfl⟩ := hqd
      right
      have h1 : q * e ∣ q * (W * q ^ v) := by
        calc q * e ∣ W * q ^ (v + 1) := hdvd
          _ = q * (W * q ^ v) := by rw [pow_succ]; ring
      have he : e ∣ W * q ^ v := (Nat.mul_dvd_mul_iff_left hq.pos).mp h1
      have helt : e < W * q ^ v := by
        have : q * e < q * (W * q ^ v) := by
          calc q * e < W * q ^ (v + 1) := hlt
            _ = q * (W * q ^ v) := by rw [pow_succ]; ring
        exact Nat.lt_of_mul_lt_mul_left this
      exact ⟨e, ⟨he, helt⟩, rfl⟩
    · left
      have hcop_dq : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hqd).symm
      exact ⟨(hcop_dq.pow_right (v + 1)).dvd_of_dvd_mul_right hdvd, hW0⟩
  · rintro (⟨hdW, _⟩ | ⟨e, ⟨he, helt⟩, rfl⟩)
    · refine ⟨dvd_mul_of_dvd_left hdW _, ?_⟩
      have hle : d ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) hdW
      have hq1 : 1 < q ^ (v + 1) := one_lt_pow₀ hq.one_lt (by omega)
      exact lt_of_le_of_lt hle (lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hW0) hq1)
    · refine ⟨?_, ?_⟩
      · calc q * e ∣ q * (W * q ^ v) := Nat.mul_dvd_mul_left q he
          _ = W * q ^ (v + 1) := by rw [pow_succ]; ring
      · calc q * e < q * (W * q ^ v) := Nat.mul_lt_mul_of_pos_left helt hq.pos
          _ = W * q ^ (v + 1) := by rw [pow_succ]; ring

private lemma disjoint_coprime_image {S1 S2 : Finset ℕ} {A q : ℕ} (hq : q.Prime)
    (hcop : A.Coprime q) (h1 : ∀ d ∈ S1, d ∣ A) :
    Disjoint S1 (S2.image (q * ·)) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd2
  have hqA : q ∣ A := dvd_trans (dvd_mul_right q e) (h1 (q * e) hd1)
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqA dvd_rfl)

private lemma lift_coprime {A q : ℕ} (hq : q.Prime) (hcop : A.Coprime q) (hqle : q ≤ 700)
    (hcov : Covers A.properDivisors 39 (sigma 1 A - A - 39))
    (hbig : 2619000 ≤ sigma 1 A - A)
    (hrat : A ≤ 2 * (sigma 1 A - A)) :
    Covers (A * q).properDivisors 39 (sigma 1 (A * q) - A * q - 39) ∧
    2619000 ≤ sigma 1 (A * q) - A * q ∧
    A * q ≤ 2 * (sigma 1 (A * q) - A * q) := by
  have hA0 : A ≠ 0 := by
    intro h; subst h; simp at hbig
  set SA := sigma 1 A - A
  have hSA_eq : A.properDivisors.sum id = SA := by
    have := sigma_eq_properSum_add_self A
    omega
  have hSA39 : SA - 39 + 39 = SA := by omega
  have hAq_sig : sigma 1 (A * q) - A * q = (q + 1) * SA + A := by
    have h1 : sigma 1 (A * q) = sigma 1 A * sigma 1 q :=
      isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [sigma_one_prime hq] at h1
    have hleA : A ≤ sigma 1 A := by have := sigma_eq_properSum_add_self A; omega
    have hSA_add : SA + A = sigma 1 A := Nat.sub_add_cancel hleA
    zify [hleA, show A * q ≤ sigma 1 (A * q) by
      have := sigma_eq_properSum_add_self (A * q); omega]
    have hSAz : (SA : ℤ) + (A : ℤ) = (sigma 1 A : ℤ) := by exact_mod_cast hSA_add
    have h1z : (sigma 1 (A * q) : ℤ) = (sigma 1 A : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast h1
    nlinarith only [hSAz, h1z]
  have hpart := properDivisors_mul_prime_coprime hq hcop
  have hdisj : Disjoint A.properDivisors (A.properDivisors.image (q * ·)) :=
    disjoint_coprime_image hq hcop (fun d hd => (Nat.mem_properDivisors.mp hd).1)
  have hS1_cov : Covers (A.properDivisors ∪ A.properDivisors.image (q * ·))
      (39 + q * 39) ((SA - 39) + q * (SA - 39)) :=
    covers_scale_union hdisj hcov hcov hq.pos (by omega) (by omega)
  have hS1_cov2 : Covers (A.properDivisors ∪ A.properDivisors.image (q * ·))
      39 ((SA - 39) + q * (SA - 39)) :=
    covers_union (covers_mono Finset.subset_union_left hcov) hS1_cov
      (by nlinarith only [hbig, hqle, hSA39])
  have hA_nmem : A ∉ A.properDivisors ∪ A.properDivisors.image (q * ·) := by
    simp only [Finset.mem_union, Nat.mem_properDivisors, Finset.mem_image, not_or, not_and,
      not_exists]
    refine ⟨fun _ hlt => lt_irrefl A hlt, fun e _ heq => ?_⟩
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨e, heq.symm⟩ dvd_rfl)
  have hA_le : 39 + A ≤ (SA - 39) + q * (SA - 39) + 1 := by
    have hq2 := hq.two_le
    nlinarith only [hrat, hbig, hq2, hSA39]
  have hAq_cov0 : Covers (A * q).properDivisors 39 (((SA - 39) + q * (SA - 39)) + A) := by
    rw [hpart]
    exact covers_insert hS1_cov2 hA_nmem hA_le
  have hAq_sum : (A * q).properDivisors.sum id = sigma 1 (A * q) - A * q := by
    have := sigma_eq_properSum_add_self (A * q); omega
  have hmid : (A * q).properDivisors.sum id ≤ 2 * (((SA - 39) + q * (SA - 39)) + A) + 1 := by
    rw [hAq_sum, hAq_sig]
    have hq2 := hq.two_le
    nlinarith only [hbig, hq2, hSA39]
  have hAq_cov : Covers (A * q).properDivisors 39 (sigma 1 (A * q) - A * q - 39) := by
    have h := covers_symm hAq_cov0 hmid
    rwa [hAq_sum] at h
  refine ⟨hAq_cov, ?_, ?_⟩
  · rw [hAq_sig]; have := hq.two_le; nlinarith only [hbig, this]
  · rw [hAq_sig]; have := hq.two_le; nlinarith only [hrat, this]

private lemma lift_same_prime {W q v : ℕ} (hW0 : W ≠ 0) (hq : q.Prime) (hcop : W.Coprime q)
    (hq11 : 11 ≤ q) (hqle : q ≤ 700) (hv : 1 ≤ v)
    (hcovA : Covers (W * q ^ v).properDivisors 39 (sigma 1 (W * q ^ v) - W * q ^ v - 39))
    (hbigA : 2619000 ≤ sigma 1 (W * q ^ v) - W * q ^ v)
    (hratA : W * q ^ v ≤ 2 * (sigma 1 (W * q ^ v) - W * q ^ v))
    (hcovW : Covers W.divisors 175 875) :
    Covers (W * q ^ (v + 1)).properDivisors 39 (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) - 39) ∧
    2619000 ≤ sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) ∧
    W * q ^ (v + 1) ≤ 2 * (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1)) := by
  set A := W * q ^ v
  set SA := sigma 1 A - A
  have hsig_next : sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) = sigma 1 W + q * SA := by
    have h1 : sigma 1 (W * q ^ (v + 1)) = sigma 1 W * sigma 1 (q ^ (v + 1)) :=
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (v + 1))
    have h2 : sigma 1 A = sigma 1 W * sigma 1 (q ^ v) :=
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right v)
    have hq_rec : sigma 1 (q ^ (v + 1)) = q * sigma 1 (q ^ v) + 1 := by
      rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
          Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp_rw [pow_succ']
    have hA_le : A ≤ sigma 1 A := by have := sigma_eq_properSum_add_self A; omega
    have hSA_add : SA + A = sigma 1 A := Nat.sub_add_cancel hA_le
    have hAq_eq : W * q ^ (v + 1) = q * A := by dsimp only [A]; rw [pow_succ]; ring
    have hAq_le : W * q ^ (v + 1) ≤ sigma 1 (W * q ^ (v + 1)) := by
      have := sigma_eq_properSum_add_self (W * q ^ (v + 1)); omega
    zify [hA_le, hAq_le]
    have hSAz : (SA : ℤ) + (A : ℤ) = (sigma 1 A : ℤ) := by exact_mod_cast hSA_add
    have h1z : (sigma 1 (W * q ^ (v + 1)) : ℤ) =
        (sigma 1 W : ℤ) * ((q : ℤ) * (sigma 1 (q ^ v) : ℤ) + 1) := by
      rw [h1, hq_rec]; push_cast; ring
    have h2z : (sigma 1 A : ℤ) = (sigma 1 W : ℤ) * (sigma 1 (q ^ v) : ℤ) := by exact_mod_cast h2
    have h3z : (W * q ^ (v + 1) : ℤ) = (q : ℤ) * (A : ℤ) := by exact_mod_cast hAq_eq
    nlinarith only [hSAz, h1z, h2z, h3z]
  have hpart := properDivisors_mul_prime_pow hW0 hq hcop hv
  have hdisj : Disjoint W.divisors (A.properDivisors.image (q * ·)) :=
    disjoint_coprime_image hq hcop (fun d hd => (Nat.mem_divisors.mp hd).1)
  have hcovW' : Covers W.divisors 175 (175 + q) :=
    covers_subinterval le_rfl (by omega) hcovW
  have hSA39 : SA - 39 + 39 = SA := by omega
  have hscaled : Covers (W * q ^ (v + 1)).properDivisors
      (175 + q * 39) ((175 + q) + q * (SA - 39)) := by
    rw [hpart]
    exact covers_scale_union hdisj hcovW' hcovA hq.pos (by omega) (by omega)
  have hsubA : A.properDivisors ⊆ (W * q ^ (v + 1)).properDivisors := by
    intro d hd
    obtain ⟨hdA, hdlt⟩ := Nat.mem_properDivisors.mp hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans hdA ⟨q, by dsimp only [A]; rw [pow_succ]; ring⟩, ?_⟩
    have hAq : W * q ^ (v + 1) = A * q := by dsimp only [A]; rw [pow_succ]; ring
    rw [hAq]
    exact lt_of_lt_of_le hdlt (Nat.le_mul_of_pos_right A hq.pos)
  have hcov0 : Covers (W * q ^ (v + 1)).properDivisors 39 ((175 + q) + q * (SA - 39)) :=
    covers_union (covers_mono hsubA hcovA) hscaled (by nlinarith only [hbigA, hqle, hSA39])
  -- Symmetry check: sigma 1 W ≤ sigma 1 A / (q + 1) ≤ 3 * SA / 12 < SA
  have hsigW_le : sigma 1 W ≤ SA := by
    have h1 : (q + 1) * sigma 1 W ≤ sigma 1 A := by
      have hmul : sigma 1 A = sigma 1 W * sigma 1 (q ^ v) :=
        isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right v)
      have hqv : q + 1 ≤ sigma 1 (q ^ v) := by
        rw [sigma_one_apply_prime_pow hq]
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hv
        rw [Finset.sum_range_succ']
        have hsub' : {0} ⊆ Finset.range (u + 1) := by simp
        have hsum' := Finset.sum_le_sum_of_subset (f := fun i => q ^ (i + 1)) hsub'
        simp only [Finset.sum_singleton, zero_add, pow_one, pow_zero] at hsum' ⊢
        omega
      rw [hmul, mul_comm]
      exact Nat.mul_le_mul_left _ hqv
    have hA_le : A ≤ sigma 1 A := by have := sigma_eq_properSum_add_self A; omega
    have hsigA_le : sigma 1 A ≤ 3 * SA := by omega
    nlinarith only [h1, hsigA_le, hq11]
  have hsum_eq : (W * q ^ (v + 1)).properDivisors.sum id = sigma 1 W + q * SA := by
    have := sigma_eq_properSum_add_self (W * q ^ (v + 1)); omega
  have hmid : (W * q ^ (v + 1)).properDivisors.sum id ≤
      2 * ((175 + q) + q * (SA - 39)) + 1 := by
    rw [hsum_eq]
    nlinarith only [hsigW_le, hbigA, hq11, hSA39]
  have hcov_final : Covers (W * q ^ (v + 1)).properDivisors 39
      (sigma 1 (W * q ^ (v + 1)) - W * q ^ (v + 1) - 39) := by
    have h := covers_symm hcov0 hmid
    rw [hsum_eq, ← hsig_next] at h
    exact h
  refine ⟨hcov_final, ?_, ?_⟩
  · rw [hsig_next]; nlinarith only [hbigA, hq11]
  · rw [hsig_next]
    have hAq : W * q ^ (v + 1) = q * A := by dsimp only [A]; rw [pow_succ]; ring
    rw [hAq]
    nlinarith only [hratA]

/- Section 2: Bitmask soundness -/

private def addBit (B mask d : ℕ) : ℕ :=
  (mask ||| (mask <<< d)) % (1 <<< (B + 1))

private def maskOfList (B : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => addBit B acc d) 1

private lemma testBit_addBit {B mask d x : ℕ} (hx : x ≤ B) :
    (addBit B mask d).testBit x = (mask.testBit x || (decide (d ≤ x) && mask.testBit (x - d))) := by
  unfold addBit
  rw [Nat.shiftLeft_eq 1 (B + 1), one_mul, Nat.testBit_mod_two_pow]
  have hlt : x < B + 1 := by omega
  simp only [hlt, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]

private lemma maskOfList_sound {B : ℕ} (S : Finset ℕ) (ds : List ℕ)
    (hsub : ∀ d ∈ ds, d ∈ S) (hnd : ds.Nodup) :
    ∀ x ≤ B, (maskOfList B ds).testBit x = true → ∃ T ⊆ S, T.sum id = x := by
  unfold maskOfList
  have hgen2 : ∀ (ds : List ℕ) (U : Finset ℕ) (mask : ℕ),
      U ⊆ S → (∀ d ∈ ds, d ∈ S ∧ d ∉ U) → ds.Nodup →
      (∀ x ≤ B, mask.testBit x = true → ∃ T ⊆ U, T.sum id = x) →
      ∀ x ≤ B, (ds.foldl (fun acc d => addBit B acc d) mask).testBit x = true →
        ∃ T ⊆ S, T.sum id = x := by
    intro ds
    induction ds with
    | nil =>
      intro U mask hUS _ _ hmask x hx hb
      obtain ⟨T, hTU, hsum⟩ := hmask x hx hb
      exact ⟨T, hTU.trans hUS, hsum⟩
    | cons d ds' ih =>
      intro U mask hUS hmem hnd hmask x hx hb
      simp only [List.foldl_cons] at hb
      have hd_mem := hmem d (by simp)
      have hnd' := List.nodup_cons.mp hnd
      refine ih (insert d U) (addBit B mask d)
        (Finset.insert_subset hd_mem.1 hUS)
        (fun e he => ⟨(hmem e (by simp [he])).1, by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hnd'.1 (h ▸ he), (hmem e (by simp [he])).2⟩⟩)
        hnd'.2 ?_ x hx hb
      intro y hy hby
      rw [testBit_addBit hy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hby
      rcases hby with h1 | ⟨hdy, h2⟩
      · obtain ⟨T, hTU, hsum⟩ := hmask y hy h1
        exact ⟨T, hTU.trans (Finset.subset_insert d U), hsum⟩
      · obtain ⟨T, hTU, hsum⟩ := hmask (y - d) (by omega) h2
        have hdT : d ∉ T := fun hm => hd_mem.2 (hTU hm)
        refine ⟨insert d T, Finset.insert_subset_insert d hTU, ?_⟩
        rw [Finset.sum_insert hdT, hsum]
        simp only [id_eq]
        omega
  exact hgen2 ds ∅ 1 (Finset.empty_subset _) (fun d hd => ⟨hsub d hd, by simp⟩) hnd
    (fun x _ hb => by
      have hx0 : x = 0 := by
        cases x with
        | zero => rfl
        | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at hb
      exact ⟨∅, Finset.empty_subset _, by simp [hx0]⟩)

/- Section 3: Prime table, prefix classification, and p8 < 700 -/

private def primeAt : ℕ → ℕ
  | 0 => 11 | 1 => 13 | 2 => 17 | 3 => 19 | 4 => 23 | 5 => 29 | 6 => 31
  | 7 => 37 | 8 => 41 | 9 => 43 | 10 => 47 | 11 => 53 | 12 => 59 | 13 => 61
  | 14 => 67 | 15 => 71 | 16 => 73 | 17 => 79 | 18 => 83 | 19 => 89 | 20 => 97
  | _ => 101

private def windowProd (idx : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => primeAt idx * windowProd (idx + 1) k

private def windowPredProd (idx : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (primeAt idx - 1) * windowPredProd (idx + 1) k

private lemma primeAt_ge_eleven : ∀ i ∈ Finset.range 21, 11 ≤ primeAt i := by decide

set_option maxRecDepth 20000 in
private lemma primeAt_no_prime_between_fin :
    ∀ i ∈ Finset.range 20, ∀ q ∈ Finset.Ioo (primeAt i) (primeAt (i + 1)), ¬ q.Prime := by
  decide

private lemma primeAt_next_of_gt {idx q : ℕ} (hidx : idx < 20) (hq : q.Prime)
    (hgt : primeAt idx < q) : primeAt (idx + 1) ≤ q := by
  by_contra! hlt
  exact primeAt_no_prime_between_fin idx (Finset.mem_range.mpr hidx) q
    (Finset.mem_Ioo.mpr ⟨hgt, hlt⟩) hq

private def prodPow (L : List ℕ) (a : ℕ → ℕ) : ℕ :=
  (L.map fun p => p ^ a p).prod

private def prodSig (L : List ℕ) (a : ℕ → ℕ) : ℕ :=
  (L.map fun p => sigma 1 (p ^ a p)).prod

private lemma windowProd_pos (idx k : ℕ) (h : idx + k ≤ 21) :
    0 < windowProd idx k := by
  induction k generalizing idx with
  | zero => simp [windowProd]
  | succ k ih =>
    simp only [windowProd]
    have hge : 11 ≤ primeAt idx := primeAt_ge_eleven idx (Finset.mem_range.mpr (by omega))
    exact Nat.mul_pos (by omega) (ih (idx + 1) (by omega))

private lemma windowPredProd_pos (idx k : ℕ) (h : idx + k ≤ 21) :
    0 < windowPredProd idx k := by
  induction k generalizing idx with
  | zero => simp [windowPredProd]
  | succ k ih =>
    simp only [windowPredProd]
    have hge : 11 ≤ primeAt idx := primeAt_ge_eleven idx (Finset.mem_range.mpr (by omega))
    exact Nat.mul_pos (by omega) (ih (idx + 1) (by omega))

private lemma prodPow_pos (L : List ℕ) (a : ℕ → ℕ) (hL : ∀ p ∈ L, p.Prime) :
    0 < prodPow L a := by
  induction L with
  | nil => simp [prodPow]
  | cons p L' ih =>
    simp only [prodPow, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hL p (by simp)).pos _) (ih (fun q hq => hL q (by simp [hq])))

private lemma sigma_mul_pred_lt_of_le {p q a : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p) :
    sigma 1 (p ^ a) * (q - 1) < p ^ a * q := by
  have hlt := sigma_prime_pow_mul_pred_lt hp a
  have h1 : sigma 1 (p ^ a) * (q - 1) * (p - 1) < p ^ a * p * (q - 1) := by
    have hm := Nat.mul_lt_mul_of_pos_right hlt (show 0 < q - 1 by omega)
    linarith only [hm]
  have h2 : p * (q - 1) ≤ (p - 1) * q := by
    zify [show 1 ≤ q by omega, hp.one_lt.le]
    nlinarith only [hqp]
  have h3 : p ^ a * p * (q - 1) ≤ p ^ a * q * (p - 1) := by
    calc p ^ a * p * (q - 1) = p ^ a * (p * (q - 1)) := by ring
      _ ≤ p ^ a * ((p - 1) * q) := Nat.mul_le_mul_left _ h2
      _ = p ^ a * q * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h3)

private lemma list_ge_window (L : List ℕ) (a : ℕ → ℕ) (idx : ℕ)
    (hpair : L.Pairwise (· < ·))
    (hprime : ∀ p ∈ L, p.Prime)
    (ha : ∀ p ∈ L, 1 ≤ a p)
    (hbound : idx + L.length ≤ 21)
    (hhead : ∀ p, L.head? = some p → primeAt idx ≤ p) :
    windowProd idx L.length ≤ prodPow L a ∧
    (L ≠ [] → prodSig L a * windowPredProd idx L.length <
      prodPow L a * windowProd idx L.length) := by
  induction L generalizing idx with
  | nil => simp [windowProd, prodPow]
  | cons p L' ih =>
    have hp_prime : p.Prime := hprime p (by simp)
    have ha_p : 1 ≤ a p := ha p (by simp)
    have hp_ge : primeAt idx ≤ p := hhead p rfl
    have hidx_lt : idx < 21 := by simp only [List.length_cons] at hbound; omega
    have hq_ge11 : 11 ≤ primeAt idx := primeAt_ge_eleven idx (Finset.mem_range.mpr hidx_lt)
    have hstep1 : primeAt idx ≤ p ^ a p := hp_ge.trans (Nat.le_self_pow (by omega) p)
    have hstep2 : sigma 1 (p ^ a p) * (primeAt idx - 1) < p ^ a p * primeAt idx :=
      sigma_mul_pred_lt_of_le hp_prime (by omega) hp_ge
    cases L' with
    | nil =>
      simp only [List.length_singleton, windowProd, windowPredProd, prodPow, prodSig,
        List.map_singleton, List.prod_singleton, mul_one]
      exact ⟨hstep1, fun _ => hstep2⟩
    | cons q L'' =>
      have hpair' : (q :: L'').Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
      have hpq : p < q := (List.pairwise_cons.mp hpair).1 q (by simp)
      have hq_prime : q.Prime := hprime q (by simp)
      have hhead' : ∀ r, (q :: L'').head? = some r → primeAt (idx + 1) ≤ r := by
        intro r hr
        simp only [List.head?_cons, Option.some.injEq] at hr
        subst hr
        exact primeAt_next_of_gt (by simp only [List.length_cons] at hbound; omega)
          hq_prime (lt_of_le_of_lt hp_ge hpq)
      have ⟨hih1, hih2⟩ := ih (idx + 1) hpair'
        (fun r hr => hprime r (by simp [hr]))
        (fun r hr => ha r (by simp [hr]))
        (by simp only [List.length_cons] at hbound ⊢; omega) hhead'
      have hih2' := hih2 (by simp)
      simp only [List.length_cons] at hih1 hih2' ⊢
      simp only [windowProd, windowPredProd, prodPow, prodSig, List.map_cons, List.prod_cons]
      constructor
      · exact Nat.mul_le_mul hstep1 hih1
      · intro _
        have hpos1 : 0 < sigma 1 (p ^ a p) * (primeAt idx - 1) := by
          have hs : 0 < sigma 1 (p ^ a p) := by
            rw [sigma_one_apply_prime_pow hp_prime, Finset.sum_range_succ']
            simp only [pow_zero]; omega
          exact Nat.mul_pos hs (by omega)
        have hpos2 : 0 < prodPow (q :: L'') a * windowProd (idx + 1) (L''.length + 1) :=
          Nat.mul_pos
            (prodPow_pos (q :: L'') a (fun r hr => hprime r (by simp [hr])))
            (windowProd_pos (idx + 1) (L''.length + 1) (by simp only [List.length_cons] at hbound; omega))
        calc sigma 1 (p ^ a p) * prodSig (q :: L'') a *
              ((primeAt idx - 1) * windowPredProd (idx + 1) (L''.length + 1))
            = (sigma 1 (p ^ a p) * (primeAt idx - 1)) *
              (prodSig (q :: L'') a * windowPredProd (idx + 1) (L''.length + 1)) := by ring
          _ < (sigma 1 (p ^ a p) * (primeAt idx - 1)) *
              (prodPow (q :: L'') a * windowProd (idx + 1) (L''.length + 1)) :=
              Nat.mul_lt_mul_of_pos_left hih2' hpos1
          _ < (p ^ a p * primeAt idx) *
              (prodPow (q :: L'') a * windowProd (idx + 1) (L''.length + 1)) :=
              Nat.mul_lt_mul_of_pos_right hstep2 hpos2
          _ = p ^ a p * prodPow (q :: L'') a *
              (primeAt idx * windowProd (idx + 1) (L''.length + 1)) := by ring

private lemma list_get_ge_primeAt (L : List ℕ) (idx : ℕ)
    (hpair : L.Pairwise (· < ·)) (hprime : ∀ p ∈ L, p.Prime)
    (hbound : idx + L.length ≤ 21)
    (hhead : ∀ p, L.head? = some p → primeAt idx ≤ p) :
    ∀ j (hj : j < L.length), primeAt (idx + j) ≤ L[j] := by
  induction L generalizing idx with
  | nil => intro j hj; simp at hj
  | cons p L' ih =>
    intro j hj
    cases j with
    | zero => exact hhead p rfl
    | succ j' =>
      cases L' with
      | nil => simp at hj
      | cons q L'' =>
        have hpair' := (List.pairwise_cons.mp hpair).2
        have hpq : p < q := (List.pairwise_cons.mp hpair).1 q (by simp)
        have hhead' : ∀ r, (q :: L'').head? = some r → primeAt (idx + 1) ≤ r := by
          intro r hr
          simp only [List.head?_cons, Option.some.injEq] at hr
          subst hr
          exact primeAt_next_of_gt (by simp only [List.length_cons] at hbound; omega)
            (hprime q (by simp)) (lt_of_le_of_lt (hhead p rfl) hpq)
        have hres := ih (idx + 1) hpair' (fun r hr => hprime r (by simp [hr]))
          (by simp only [List.length_cons] at hbound ⊢; omega) hhead' j'
          (by simp only [List.length_cons] at hj ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres

private def valid5List : List (List ℕ) :=
  [ [11, 13, 17, 19, 23],
    [11, 13, 17, 19, 29],
    [11, 13, 17, 19, 31],
    [11, 13, 17, 19, 37],
    [11, 13, 17, 23, 29],
    [11, 13, 17, 23, 31],
    [11, 13, 19, 23, 29] ]

private def checkPrefix5 : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, d, idx, num, den, acc =>
    let k := 9 - d
    if idx + k > 21 then false
    else if 2 * num * windowProd idx k ≤ 3 * den * windowPredProd idx k then true
    else if d == 5 then decide (acc.reverse ∈ valid5List)
    else
      let p := primeAt idx
      checkPrefix5 fuel (d + 1) (idx + 1) (num * p) (den * (p - 1)) (p :: acc) &&
      (if d == 0 then true else checkPrefix5 fuel d (idx + 1) num den acc)

private theorem checkPrefix5_ok : checkPrefix5 30 0 0 1 1 [] = true := by decide

private lemma checkPrefix5_sound (fuel : ℕ) :
    ∀ (d idx num den : ℕ) (acc rem : List ℕ) (a : ℕ → ℕ),
      checkPrefix5 fuel d idx num den acc = true →
      d ≤ 5 → rem.length = 9 - d →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime) →
      (∀ p ∈ rem, 1 ≤ a p) →
      (∀ p, rem.head? = some p → primeAt idx ≤ p) →
      (d = 0 → rem.head? = some 11) →
      0 < num → 0 < den →
      3 * den * prodPow rem a < 2 * num * prodSig rem a →
      acc.reverse ++ rem.take (5 - d) ∈ valid5List := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [checkPrefix5] at h
  | succ fuel ih =>
    intro d idx num den acc rem a hcheck hd5 hlen hpair hprime ha hhead hd0 hnum hden hab
    simp only [checkPrefix5] at hcheck
    by_cases hidx : idx + (9 - d) > 21
    · simp [hidx] at hcheck
    simp only [hidx, ↓reduceIte] at hcheck
    have hrem_ne : rem ≠ [] := by intro h; simp [h] at hlen; omega
    have ⟨_, hwin2⟩ := list_ge_window rem a idx hpair hprime ha (by omega) hhead
    have hwin2' := hwin2 hrem_ne
    rw [hlen] at hwin2'
    by_cases hpr : 2 * num * windowProd idx (9 - d) ≤ 3 * den * windowPredProd idx (9 - d)
    · exfalso
      have h1 : 2 * num * (prodSig rem a * windowPredProd idx (9 - d)) <
          2 * num * (prodPow rem a * windowProd idx (9 - d)) :=
        Nat.mul_lt_mul_of_pos_left hwin2' (by omega)
      have h2 : 2 * num * windowProd idx (9 - d) * prodPow rem a ≤
          3 * den * windowPredProd idx (9 - d) * prodPow rem a :=
        Nat.mul_le_mul_right _ hpr
      have h3 : 2 * num * prodSig rem a * windowPredProd idx (9 - d) <
          3 * den * prodPow rem a * windowPredProd idx (9 - d) := by
        calc 2 * num * prodSig rem a * windowPredProd idx (9 - d)
            = 2 * num * (prodSig rem a * windowPredProd idx (9 - d)) := by ring
          _ < 2 * num * (prodPow rem a * windowProd idx (9 - d)) := h1
          _ = 2 * num * windowProd idx (9 - d) * prodPow rem a := by ring
          _ ≤ 3 * den * windowPredProd idx (9 - d) * prodPow rem a := h2
          _ = 3 * den * prodPow rem a * windowPredProd idx (9 - d) := by ring
      have h4 := Nat.lt_of_mul_lt_mul_right h3
      omega
    simp only [hpr, ↓reduceIte] at hcheck
    by_cases hdeq : d = 5
    · subst hdeq
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hcheck
      simpa using hcheck
    · have hdb : (d == 5) = false := beq_false_of_ne hdeq
      simp only [hdb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      cases rem with
      | nil => exact absurd rfl hrem_ne
      | cons p rem' =>
        have hp_prime := hprime p (by simp)
        have ha_p := ha p (by simp)
        have hp_ge := hhead p rfl
        have hidx20 : idx < 20 := by omega
        rcases eq_or_lt_of_le hp_ge with hpeq | hpgt
        · have hrem'_len : rem'.length = 9 - (d + 1) := by simp only [List.length_cons] at hlen; omega
          have hrem'_pair := (List.pairwise_cons.mp hpair).2
          have hrem'_prime : ∀ q ∈ rem', q.Prime := fun q hq => hprime q (by simp [hq])
          have hrem'_a : ∀ q ∈ rem', 1 ≤ a q := fun q hq => ha q (by simp [hq])
          have hrem'_head : ∀ q, rem'.head? = some q → primeAt (idx + 1) ≤ q := by
            intro q hq
            have hq_mem := List.mem_of_head? hq
            have hpq := (List.pairwise_cons.mp hpair).1 q hq_mem
            exact primeAt_next_of_gt hidx20 (hrem'_prime q hq_mem) (hpeq ▸ hpq)
          have hsig_lt := sigma_prime_pow_mul_pred_lt hp_prime (a p)
          have hab' : 3 * (den * (p - 1)) * prodPow rem' a <
              2 * (num * p) * prodSig rem' a := by
            simp only [prodPow, prodSig, List.map_cons, List.prod_cons] at hab
            have hp1_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
            have h1 : 3 * (den * (p - 1)) * prodPow rem' a * p ^ a p <
                2 * num * (sigma 1 (p ^ a p) * (p - 1)) * prodSig rem' a := by
              have hm := Nat.mul_lt_mul_of_pos_right hab hp1_pos
              dsimp only [prodPow, prodSig]
              linarith only [hm]
            have h2 : 2 * num * (sigma 1 (p ^ a p) * (p - 1)) * prodSig rem' a <
                2 * num * (p ^ a p * p) * prodSig rem' a := by
              have hsp : 0 < prodSig rem' a := by
                have hpos : ∀ q ∈ rem', 0 < sigma 1 (q ^ a q) := fun q hq => by
                  rw [sigma_one_apply_prime_pow (hrem'_prime q hq), Finset.sum_range_succ']
                  simp only [pow_zero]; omega
                exact List.prod_pos fun x hx => by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hpos q hq
              have h3 := Nat.mul_lt_mul_of_pos_left hsig_lt (show 0 < 2 * num by omega)
              exact Nat.mul_lt_mul_of_pos_right h3 hsp
            have h3 : 3 * (den * (p - 1)) * prodPow rem' a * p ^ a p <
                2 * (num * p) * prodSig rem' a * p ^ a p := by
              calc _ < 2 * num * (p ^ a p * p) * prodSig rem' a := lt_trans h1 h2
                _ = 2 * (num * p) * prodSig rem' a * p ^ a p := by ring
            exact Nat.lt_of_mul_lt_mul_right h3
          have hck1 := hcheck.1
          rw [hpeq] at hck1
          have hres := ih (d + 1) (idx + 1) (num * p) (den * (p - 1)) (p :: acc) rem' a hck1
            (by omega) hrem'_len hrem'_pair hrem'_prime hrem'_a hrem'_head
            (fun h => by omega) (Nat.mul_pos hnum hp_prime.pos)
            (Nat.mul_pos hden (by have := hp_prime.two_le; omega)) hab'
          have htake : (p :: rem').take (5 - d) = p :: rem'.take (5 - (d + 1)) := by
            have : 5 - d = (5 - (d + 1)) + 1 := by omega
            rw [this, List.take_succ_cons]
          rw [htake]
          simpa [List.reverse_cons, List.append_assoc] using hres
        · by_cases hd0' : d = 0
          · exfalso
            have h11 := hd0 hd0'
            simp only [List.head?_cons, Option.some.injEq] at h11
            have hge11 : 11 ≤ primeAt idx := primeAt_ge_eleven idx (Finset.mem_range.mpr (by omega))
            omega
          · have hdb0 : (d == 0) = false := beq_false_of_ne hd0'
            have hck2 := hcheck.2
            simp only [hdb0, Bool.false_eq_true, ↓reduceIte] at hck2
            have hp_next := primeAt_next_of_gt hidx20 hp_prime hpgt
            have hhead' : ∀ q, (p :: rem').head? = some q → primeAt (idx + 1) ≤ q := by
              intro q hq
              simp only [List.head?_cons, Option.some.injEq] at hq
              subst hq
              exact hp_next
            exact ih d (idx + 1) num den acc (p :: rem') a hck2 hd5 hlen hpair hprime ha hhead'
              (fun h => absurd h hd0') hnum hden hab

private lemma p8_lt_700 (L : List ℕ) (a : ℕ → ℕ)
    (hlen : L.length = 9) (hpair : L.Pairwise (· < ·))
    (hprime : ∀ p ∈ L, p.Prime)
    (hhead : ∀ p, L.head? = some p → 11 ≤ p)
    (hab : 3 * prodPow L a < 2 * prodSig L a) :
    L[7]'(by omega) < 700 := by
  by_contra! hge
  have hget := list_get_ge_primeAt L 0 hpair hprime (by omega)
    (fun p hp => by simpa [primeAt] using hhead p hp)
  have h78 : L[7]'(by omega) < L[8]'(by omega) :=
    List.pairwise_iff_getElem.mp hpair 7 8 (by omega) (by omega) (by decide)
  have hge8 : 700 ≤ L[8]'(by omega) := by omega
  have h1 : ∀ j (hj : j < 9),
      let b := if j < 7 then primeAt j else 700
      sigma 1 (L[j]'(by omega) ^ a (L[j]'(by omega))) * (b - 1) <
      L[j]'(by omega) ^ a (L[j]'(by omega)) * b := by
    intro j hj
    dsimp only
    have hpj : (L[j]'(by omega)).Prime := hprime _ (List.getElem_mem _)
    split_ifs with h7
    · have hg := hget j (by omega)
      simp only [zero_add] at hg
      have h11 := primeAt_ge_eleven j (Finset.mem_range.mpr (by omega))
      exact sigma_mul_pred_lt_of_le hpj (by omega) hg
    · have hg : 700 ≤ L[j]'(by omega) := by
        have : j = 7 ∨ j = 8 := by omega
        rcases this with rfl | rfl <;> omega
      exact sigma_mul_pred_lt_of_le hpj (by decide) hg
  have hmul9 : ∀ (L : List ℕ) (hlen' : L.length = 9),
      (∀ j (hj : j < 9),
        let b := if j < 7 then primeAt j else 700
        sigma 1 (L[j]'(by omega) ^ a (L[j]'(by omega))) * (b - 1) <
        L[j]'(by omega) ^ a (L[j]'(by omega)) * b) →
      prodSig L a * (10 * 12 * 16 * 18 * 22 * 28 * 30 * 699 * 699) <
      prodPow L a * (11 * 13 * 17 * 19 * 23 * 29 * 31 * 700 * 700) := by
    intro L hlen hstep
    rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons, Nat.reduceAdd, Nat.reduceEqDiff,
        OfNat.zero_ne_ofNat] at hlen
    have s0 := hstep 0 (by decide)
    have s1 := hstep 1 (by decide)
    have s2 := hstep 2 (by decide)
    have s3 := hstep 3 (by decide)
    have s4 := hstep 4 (by decide)
    have s5 := hstep 5 (by decide)
    have s6 := hstep 6 (by decide)
    have s7 := hstep 7 (by decide)
    have s8 := hstep 8 (by decide)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, primeAt,
      show (0 : ℕ) < 7 by decide, show (1 : ℕ) < 7 by decide, show (2 : ℕ) < 7 by decide,
      show (3 : ℕ) < 7 by decide, show (4 : ℕ) < 7 by decide, show (5 : ℕ) < 7 by decide,
      show (6 : ℕ) < 7 by decide, show ¬ (7 : ℕ) < 7 by decide, show ¬ (8 : ℕ) < 7 by decide,
      ↓reduceIte] at s0 s1 s2 s3 s4 s5 s6 s7 s8
    simp only [prodSig, prodPow, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hmul := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt s0 s1)
        (Nat.mul_lt_mul_of_lt_of_lt s2 s3))
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt s4 s5)
        (Nat.mul_lt_mul_of_lt_of_lt s6 (Nat.mul_lt_mul_of_lt_of_lt s7 s8)))
    linarith only [hmul]
  have hprod := hmul9 L hlen h1
  have harith : 2 * (11 * 13 * 17 * 19 * 23 * 29 * 31 * 700 * 700) ≤
      3 * (10 * 12 * 16 * 18 * 22 * 28 * 30 * 699 * 699) := by decide
  have h2 : 2 * prodSig L a * (10 * 12 * 16 * 18 * 22 * 28 * 30 * 699 * 699) <
      2 * prodPow L a * (11 * 13 * 17 * 19 * 23 * 29 * 31 * 700 * 700) := by
    have := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 2)
    linarith only [this]
  have h3 : 2 * prodPow L a * (11 * 13 * 17 * 19 * 23 * 29 * 31 * 700 * 700) ≤
      3 * prodPow L a * (10 * 12 * 16 * 18 * 22 * 28 * 30 * 699 * 699) := by
    have := Nat.mul_le_mul_left (prodPow L a) harith
    linarith only [this]
  have h4 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h2 h3)
  omega

/- Section 4: Base and subproduct interval certificates -/

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

private def divList : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let ds := divList ps
    ds ++ ds.map (p * ·)

private def allBitsRange (mask lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => mask.testBit lo && allBitsRange mask (lo + 1) len

private def foldGreedy (L : ℕ) : List ℕ → ℕ → Option ℕ
  | [], U => some U
  | d :: ds, U => if L + d ≤ U + 1 then foldGreedy L ds (U + d) else none

private def checkBase (ps : List ℕ) : Bool :=
  let b0 := ps.prod
  let sig := (ps.map (· + 1)).prod
  let tot := sig - b0
  let pdivs := sortList ((divList ps).filter (· < b0))
  let small := pdivs.filter (· ≤ 1000)
  let big := pdivs.filter (1000 < ·)
  let mask := maskOfList 2000 small
  decide (pdivs.Nodup) &&
  pdivs.all (fun d => decide (d < b0 ∧ b0 % d = 0)) &&
  allBitsRange mask 39 1962 &&
  match foldGreedy 39 big 2000 with
  | none => false
  | some U => decide (tot ≤ 2 * U + 1 ∧ 2619000 ≤ tot ∧ b0 ≤ 2 * tot)

private def checkSub (ps : List ℕ) : Bool :=
  let w0 := ps.prod
  let pdivs := sortList ((divList ps).filter (· < w0))
  let small := pdivs.filter (· ≤ 900)
  let mask := maskOfList 900 small
  decide (small.Nodup) &&
  small.all (fun d => decide (d ≤ w0 ∧ w0 % d = 0)) &&
  allBitsRange mask 175 701

private def allBaseLists : List (List ℕ) :=
  valid5List.map (3 :: ·)

private def allSubLists : List (List ℕ) :=
  valid5List.flatMap fun v => v.map fun p => 3 :: (v.filter (· ≠ p))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem bases_ok : allBaseLists.all checkBase = true := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem subs_ok : allSubLists.all checkSub = true := by decide

private lemma allBitsRange_sound (mask lo len : ℕ)
    (h : allBitsRange mask lo len = true) :
    ∀ x, lo ≤ x → x < lo + len → mask.testBit x = true := by
  induction len generalizing lo with
  | zero => intro x _ _; omega
  | succ len ih =>
    intro x hlo hhi
    simp only [allBitsRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 x (by omega) (by omega)

private lemma foldGreedy_sound (S : Finset ℕ) (L : ℕ) :
    ∀ (ds : List ℕ) (A : Finset ℕ) (U U' : ℕ),
      A ⊆ S → (∀ d ∈ ds, d ∈ S ∧ d ∉ A) → ds.Nodup →
      Covers A L U → foldGreedy L ds U = some U' → Covers S L U' := by
  intro ds
  induction ds with
  | nil =>
    intro A U U' hAS _ _ hcov hf
    simp only [foldGreedy, Option.some.injEq] at hf
    subst hf
    exact covers_mono hAS hcov
  | cons d ds' ih =>
    intro A U U' hAS hmem hnd hcov hf
    simp only [foldGreedy] at hf
    split_ifs at hf with hgap
    have hd := hmem d (by simp)
    have hnd' := List.nodup_cons.mp hnd
    exact ih (insert d A) (U + d) U' (Finset.insert_subset hd.1 hAS)
      (fun e he => ⟨(hmem e (by simp [he])).1, by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hnd'.1 (h ▸ he), (hmem e (by simp [he])).2⟩⟩)
      hnd'.2 (covers_insert hcov hd.2 hgap) hf

private lemma sigma_squarefree_list (ps : List ℕ)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) :
    sigma 1 ps.prod = (ps.map (· + 1)).prod := by
  induction ps with
  | nil => simp
  | cons p ps' ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hp := hpr p (by simp)
    have hcop : Nat.Coprime p ps'.prod := by
      refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
      have hex : ∀ (qs : List ℕ), p ∣ qs.prod → ∃ q ∈ qs, p ∣ q := by
        intro qs
        induction qs with
        | nil =>
          intro h
          simp only [List.prod_nil] at h
          exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.two_le; omega)
        | cons q qs ihq =>
          intro h
          rw [List.prod_cons] at h
          rcases hp.dvd_mul.mp h with h1 | h2
          · exact ⟨q, by simp, h1⟩
          · obtain ⟨r, hr, hdr⟩ := ihq h2
            exact ⟨r, by simp [hr], hdr⟩
      obtain ⟨q, hq, hdq⟩ := hex ps' hd
      have hqp := (Nat.prime_dvd_prime_iff_eq hp (hpr q (by simp [hq]))).mp hdq
      exact hnd'.1 (hqp ▸ hq)
    rw [List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_prime hp, List.map_cons, List.prod_cons,
        ih hnd'.2 (fun q hq => hpr q (by simp [hq]))]

private lemma checkBase_sound (ps : List ℕ)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) (hck : checkBase ps = true) :
    Covers ps.prod.properDivisors 39 (sigma 1 ps.prod - ps.prod - 39) ∧
    2619000 ≤ sigma 1 ps.prod - ps.prod ∧
    ps.prod ≤ 2 * (sigma 1 ps.prod - ps.prod) := by
  have hsig_eq : sigma 1 ps.prod = (ps.map (· + 1)).prod := sigma_squarefree_list ps hnd hpr
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  obtain ⟨⟨⟨hpnd, hpdvd⟩, hbits⟩, hfold⟩ := hck
  set b0 := ps.prod
  set pdivs := sortList ((divList ps).filter (· < b0))
  set small := pdivs.filter (· ≤ 1000)
  set big := pdivs.filter (1000 < ·)
  have hsmall_nd : small.Nodup := hpnd.filter _
  have hbig_nd : big.Nodup := hpnd.filter _
  have hmem_prop : ∀ d ∈ pdivs, d ∈ b0.properDivisors := fun d hd => by
    have h1 := hpdvd d hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.2, h1.1⟩
  have hsmall_sub : small.toFinset ⊆ b0.properDivisors := fun d hd =>
    hmem_prop d (List.mem_of_mem_filter (List.mem_toFinset.mp hd))
  have hcov_small : Covers small.toFinset 39 2000 := by
    intro x hx1 hx2
    have hbit := allBitsRange_sound (maskOfList 2000 small) 39 1962 hbits x hx1 (by omega)
    exact maskOfList_sound small.toFinset small (fun d hd => List.mem_toFinset.mpr hd)
      hsmall_nd x hx2 hbit
  cases hfg : foldGreedy 39 big 2000 with
  | none => rw [hfg] at hfold; simp at hfold
  | some U =>
    rw [hfg] at hfold
    simp only [decide_eq_true_eq] at hfold
    have hcovU : Covers b0.properDivisors 39 U :=
      foldGreedy_sound b0.properDivisors 39 big small.toFinset 2000 U hsmall_sub
        (fun d hd => by
          simp only [big, List.mem_filter, decide_eq_true_eq] at hd
          refine ⟨hmem_prop d hd.1, fun hm => ?_⟩
          have hm' := List.mem_toFinset.mp hm
          simp only [small, List.mem_filter, decide_eq_true_eq] at hm'
          omega)
        hbig_nd hcov_small hfg
    have hsum_eq : b0.properDivisors.sum id = sigma 1 b0 - b0 := by
      have := sigma_eq_properSum_add_self b0; omega
    have hcov := covers_symm hcovU (by rw [hsum_eq, hsig_eq]; exact hfold.1)
    rw [hsum_eq] at hcov
    rw [hsig_eq]
    exact ⟨by rwa [hsig_eq] at hcov, hfold.2.1, hfold.2.2⟩

private lemma checkSub_sound (ps : List ℕ) (hck : checkSub ps = true)
    (hw0 : ps.prod ≠ 0) :
    Covers ps.prod.divisors 175 875 := by
  simp only [checkSub, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  obtain ⟨⟨hsnd, hsdvd⟩, hbits⟩ := hck
  set w0 := ps.prod
  set small := (sortList ((divList ps).filter (· < w0))).filter (· ≤ 900)
  intro x hx1 hx2
  have hbit := allBitsRange_sound (maskOfList 900 small) 175 701 hbits x hx1 (by omega)
  exact maskOfList_sound w0.divisors small
    (fun d hd => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hsdvd d hd).2, hw0⟩)
    hsnd x (by omega) hbit

/- Section 5: Small-excess branch-and-bound verifier -/

private structure Low where
  ds : List ℕ
  bits : ℕ

private def lowInit : Low := ⟨[1, 3], 27⟩

private def lowAddOne (st : Low) (d : ℕ) : Low :=
  if d ≤ 38 then ⟨d :: st.ds, addBit 38 st.bits d⟩ else st

private def lowAddLayer (z : ℕ) (base st : Low) : Low :=
  base.ds.foldl (fun acc d => lowAddOne acc (d * z)) st

private def lowStages (p : ℕ) (base : Low) : ℕ → ℕ → Low → Low
  | 0, _, st => st
  | e + 1, pe, st =>
    if 38 < pe then st
    else lowStages p base e (pe * p) (lowAddLayer pe base st)

private def lowExtend (p e : ℕ) (base : Low) : Low :=
  if 38 < p then base else lowStages p base e p base

private def bezout : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _, _ => 0
  | k + 1, a, b, x, y =>
    if b = 0 then x else bezout k b (a % b) y (x - (a / b : ℕ) * y)

private def negInv (x m : ℕ) : ℕ := (-(bezout 128 x m 1 0) % (m : ℤ)).toNat

private def residueOut (m lo hi r : ℕ) : Bool :=
  decide (hi < r ∨ r + (hi - r) / m * m < lo)

private def scanE (g m k lo hi bits : ℕ) (useRes : Bool) : ℕ → Bool
  | 0 => true
  | h + 1 =>
    let e := g * (h + 1)
    (decide (e % 4 ≠ 2) || bits.testBit e ||
      (useRes && residueOut m lo hi ((k * (h + 1)) % m))) &&
    scanE g m k lo hi bits useRes h

private def closed (b s lo : ℕ) (low : Low) : Bool :=
  let g := Nat.gcd (2 * b) s
  let m := s / g
  let x := (2 * b) / g
  let hi := (LIMIT - 1) / b
  if 1 < m ∧ hi < lo + m then
    let k := negInv x m
    scanE g m k lo hi low.bits (decide ((x * k + 1) % m = 0)) (38 / g)
  else
    scanE g m 0 lo hi low.bits false (38 / g)

private def checkPowK1 (b s p E : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, spe =>
    if LIMIT ≤ b * pe then true
    else if 2 * b * pe ≤ s * spe then decide (s * spe ≠ 2 * b * pe + E)
    else checkPowK1 b s p E fuel (pe * p) (spe + pe * p)

private def checkK1E (b s p0 d E : ℕ) (bits : ℕ) : Bool :=
  if bits.testBit E then true
  else
    let ok1 :=
      if E < s && (s - E) % d == 0 then
        let p := (s - E) / d
        decide (p < p0 ∨ LIMIT ≤ b * p ∨ p % 2 = 0 ∨ p % 3 = 0)
      else true
    let p2 := s / d + 1
    let ok2 :=
      if p2 < p0 || LIMIT ≤ b * (p2 * p2) then true
      else checkPowK1 b s p2 E 20 (p2 * p2) (1 + p2 + p2 * p2)
    ok1 && ok2

private def checkK1 (b s p0 bits : ℕ) : Bool :=
  let d := 2 * b - s
  [2, 6, 10, 14, 18, 22, 26, 30, 34, 38].all (fun E => checkK1E b s p0 d E bits)

private def checkExps (cont : ℕ → ℕ → Low → Bool) (p mpRem b s : ℕ) (base : Low) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | efuel + 1, e, pa, sa =>
    if LIMIT ≤ b * pa * mpRem then true
    else
      cont (b * pa) (s * sa) (lowExtend p e base) &&
      checkExps cont p mpRem b s base efuel (e + 1) (pa * p) (sa + pa * p)

private def verifySmall : ℕ → ℕ → ℕ → ℕ → ℕ → Low → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, k, idx, b, s, low =>
    if 2 * b ≤ s then true
    else if idx + k > 21 then false
    else
      let mp := windowProd idx k
      let da := windowPredProd idx k
      if LIMIT ≤ b * mp then true
      else if s * mp ≤ 2 * b * da then true
      else if closed b s mp low then true
      else if k == 1 then checkK1 b s (primeAt idx) low.bits
      else
        let p := primeAt idx
        let mpRem := windowProd (idx + 1) (k - 1)
        checkExps (verifySmall fuel (k - 1) (idx + 1)) p mpRem b s low 20 1 p (1 + p) &&
        (if k == 9 then true else verifySmall fuel k (idx + 1) b s low)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem verifySmall_ok : verifySmall 40 9 0 3 4 lowInit = true := by decide

private def LowValid (b : ℕ) (low : Low) : Prop :=
  low.ds.Nodup ∧ (∀ d ∈ low.ds, d ∣ b) ∧
  (∀ x ≤ 38, low.bits.testBit x = true → ∃ T ⊆ low.ds.toFinset, T.sum id = x)

private lemma lowInit_valid : LowValid 3 lowInit := by
  refine ⟨by decide, fun d hd => by simp [lowInit] at hd; rcases hd with rfl | rfl <;> decide, ?_⟩
  intro x hx hb
  have hx' : x ∈ ({0, 1, 3, 4} : Finset ℕ) := by
    have hdec : ∀ y ∈ Finset.range 39, (27 : ℕ).testBit y = true → y ∈ ({0, 1, 3, 4} : Finset ℕ) := by decide
    exact hdec x (Finset.mem_range.mpr (by omega)) hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp [lowInit], by simp⟩
  · exact ⟨{3}, by simp [lowInit], by simp⟩
  · exact ⟨{1, 3}, by simp [lowInit], by simp⟩

private lemma lowAddOne_valid {B d : ℕ} {st : Low}
    (hst : LowValid B st) (hd : d ∣ B) (hnd : d ∉ st.ds) :
    LowValid B (lowAddOne st d) := by
  unfold lowAddOne
  split_ifs with hle
  · refine ⟨List.nodup_cons.mpr ⟨hnd, hst.1⟩, fun e he => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact hd
      · exact hst.2.1 e he', ?_⟩
    intro x hx hb
    rw [testBit_addBit hx, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hdx, h2⟩
    · obtain ⟨T, hT, hsum⟩ := hst.2.2 x hx h1
      exact ⟨T, hT.trans (by intro a ha; simp [List.mem_toFinset.mp ha]), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := hst.2.2 (x - d) (by omega) h2
      have hdT : d ∉ T := fun hm => hnd (List.mem_toFinset.mp (hT hm))
      refine ⟨insert d T, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp
        · simp [List.mem_toFinset.mp (hT ha')]
      · rw [Finset.sum_insert hdT, hsum]; simp only [id_eq]; omega
  · exact hst

private lemma lowAddLayer_valid {b p e k : ℕ} {base st : Low}
    (hp : p.Prime) (hke : k ≤ e)
    (hbase : LowValid b base)
    (hst : LowValid (b * p ^ e) st)
    (hdisj : ∀ d ∈ base.ds, d * p ^ k ∉ st.ds) :
    LowValid (b * p ^ e) (lowAddLayer (p ^ k) base st) ∧
    (∀ x ∈ (lowAddLayer (p ^ k) base st).ds, x ∈ st.ds ∨ ∃ d ∈ base.ds, x = d * p ^ k) := by
  unfold lowAddLayer
  have hgen : ∀ (ds : List ℕ) (st : Low),
      ds.Nodup → (∀ d ∈ ds, d ∣ b ∧ d * p ^ k ∉ st.ds) →
      LowValid (b * p ^ e) st →
      LowValid (b * p ^ e) (ds.foldl (fun acc d => lowAddOne acc (d * p ^ k)) st) ∧
      (∀ x ∈ (ds.foldl (fun acc d => lowAddOne acc (d * p ^ k)) st).ds,
        x ∈ st.ds ∨ ∃ d ∈ ds, x = d * p ^ k) := by
    intro ds
    induction ds with
    | nil => intro st _ _ hst; exact ⟨hst, fun x hx => Or.inl hx⟩
    | cons d ds' ih =>
      intro st hnd hmem hst
      simp only [List.foldl_cons]
      have hnd' := List.nodup_cons.mp hnd
      have hd := hmem d (by simp)
      have hdv : d * p ^ k ∣ b * p ^ e := Nat.mul_dvd_mul hd.1 (pow_dvd_pow p hke)
      have hst' := lowAddOne_valid hst hdv hd.2
      have hmem' : ∀ d' ∈ ds', d' ∣ b ∧ d' * p ^ k ∉ (lowAddOne st (d * p ^ k)).ds := by
        intro d' hd'
        refine ⟨(hmem d' (by simp [hd'])).1, ?_⟩
        unfold lowAddOne
        split_ifs
        · simp only [List.mem_cons, not_or]
          refine ⟨fun heq => hnd'.1 ((Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) heq) ▸ hd'),
                  (hmem d' (by simp [hd'])).2⟩
        · exact (hmem d' (by simp [hd'])).2
      obtain ⟨hv, hrec⟩ := ih (lowAddOne st (d * p ^ k)) hnd'.2 hmem' hst'
      refine ⟨hv, fun x hx => ?_⟩
      rcases hrec x hx with h1 | ⟨d', hd', rfl⟩
      · unfold lowAddOne at h1
        split_ifs at h1
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact Or.inr ⟨d, by simp, rfl⟩
          · exact Or.inl h2
        · exact Or.inl h1
      · exact Or.inr ⟨d', by simp [hd'], rfl⟩
  exact hgen base.ds st hbase.1 (fun d hd => ⟨hbase.2.1 d hd, hdisj d hd⟩) hst

private lemma lowStages_valid {b p e : ℕ} {base : Low}
    (hp : p.Prime) (hcop : b.Coprime p) (hbase : LowValid b base) :
    ∀ (rem k : ℕ) (st : Low),
      1 ≤ k → k + rem ≤ e + 1 →
      LowValid (b * p ^ e) st →
      (∀ x ∈ st.ds, ¬ p ^ k ∣ x) →
      LowValid (b * p ^ e) (lowStages p base rem (p ^ k) st) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hst _; exact hst
  | succ rem ih =>
    intro k st hk hke hst hndvd
    simp only [lowStages]
    split_ifs with hgt
    · exact hst
    · have hdisj : ∀ d ∈ base.ds, d * p ^ k ∉ st.ds := fun d _ hm =>
        hndvd (d * p ^ k) hm (dvd_mul_left _ _)
      obtain ⟨hst', hmem'⟩ := lowAddLayer_valid hp (by omega) hbase hst hdisj
      have hndvd' : ∀ x ∈ (lowAddLayer (p ^ k) base st).ds, ¬ p ^ (k + 1) ∣ x := by
        intro x hx hdiv
        rcases hmem' x hx with h1 | ⟨d, hd, rfl⟩
        · exact hndvd x h1 (dvd_trans (pow_dvd_pow p (by omega)) hdiv)
        · have h1 : p ^ k * p ∣ p ^ k * d := by
            rw [← pow_succ, mul_comm (p ^ k) d]; exact hdiv
          have hpd : p ∣ d := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp h1
          have hpb : p ∣ b := dvd_trans hpd (hbase.2.1 d hd)
          exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb dvd_rfl)
      have hpow : p ^ k * p = p ^ (k + 1) := (pow_succ p k).symm
      rw [hpow]
      exact ih (k + 1) (lowAddLayer (p ^ k) base st) (by omega) (by omega) hst' hndvd'

private lemma lowExtend_valid {b p e : ℕ} {base : Low}
    (hp : p.Prime) (hcop : b.Coprime p) (hbase : LowValid b base) :
    LowValid (b * p ^ e) (lowExtend p e base) := by
  have hbase_mul : LowValid (b * p ^ e) base :=
    ⟨hbase.1, fun d hd => dvd_mul_of_dvd_left (hbase.2.1 d hd) _, hbase.2.2⟩
  unfold lowExtend
  split_ifs with hgt
  · exact hbase_mul
  · have hndvd : ∀ x ∈ base.ds, ¬ p ^ 1 ∣ x := by
      intro x hx hdiv
      rw [pow_one] at hdiv
      have hpb : p ∣ b := dvd_trans hdiv (hbase.2.1 x hx)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb dvd_rfl)
    simpa [pow_one] using lowStages_valid hp hcop hbase e 1 base le_rfl (by omega) hbase_mul hndvd

private lemma residueOut_sound {m lo hi r x : ℕ} (hm : 0 < m)
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hmod : x % m = r)
    (hout : residueOut m lo hi r = true) : False := by
  simp only [residueOut, decide_eq_true_eq] at hout
  have hrx : r ≤ x := by rw [← hmod]; exact Nat.mod_le x m
  rcases hout with h1 | h2
  · omega
  · have hdiv : x = m * (x / m) + r := by rw [← hmod]; exact (Nat.div_add_mod x m).symm
    have hq : x / m ≤ (hi - r) / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; omega)
    have hq2 : m * (x / m) ≤ (hi - r) / m * m := by
      rw [mul_comm ((hi - r) / m) m]
      exact Nat.mul_le_mul_left m hq
    omega

private lemma closed_sound {b s lo r E : ℕ} {low : Low}
    (hlo : lo ≤ r) (hhi : b * r < LIMIT) (hb0 : 0 < b) (hs0 : 0 < s)
    (hE38 : E ≤ 38) (hE4 : E % 4 = 2)
    (hdvd : s ∣ 2 * b * r + E)
    (hclosed : closed b s lo low = true) :
    low.bits.testBit E = true := by
  set g := Nat.gcd (2 * b) s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hs0
  have hgb : g ∣ 2 * b := Nat.gcd_dvd_left _ _
  have hgs : g ∣ s := Nat.gcd_dvd_right _ _
  have hgE : g ∣ E := by
    have h1 : g ∣ 2 * b * r + E := dvd_trans hgs hdvd
    have h2 : g ∣ 2 * b * r := dvd_mul_of_dvd_left hgb r
    exact (Nat.dvd_add_right h2).mp h1
  obtain ⟨h, hEh⟩ := hgE
  have hh_pos : 1 ≤ h := by
    by_contra! h0
    have h0' : h = 0 := by omega
    rw [h0', mul_zero] at hEh
    omega
  have hh_le : h ≤ 38 / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm]; omega)
  have hr_hi : r ≤ (LIMIT - 1) / b := (Nat.le_div_iff_mul_le hb0).mpr (by rw [mul_comm]; omega)
  have hscan_get : ∀ (m k hi : ℕ) (useRes : Bool) (N : ℕ),
      scanE g m k lo hi low.bits useRes N = true →
      ∀ j, 1 ≤ j → j ≤ N →
        (g * j % 4 ≠ 2) ∨ low.bits.testBit (g * j) = true ∨
        (useRes = true ∧ residueOut m lo hi ((k * j) % m) = true) := by
    intro m k hi useRes N
    induction N with
    | zero => intro _ j hj1 hj2; omega
    | succ N ih =>
      intro hsc j hj1 hj2
      simp only [scanE, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hsc
      rcases eq_or_lt_of_le hj2 with rfl | hlt
      · rcases hsc.1 with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · exact ih hsc.2 j hj1 (by omega)
  unfold closed at hclosed
  dsimp only at hclosed
  set m := s / g
  set x := (2 * b) / g
  set hi := (LIMIT - 1) / b
  split_ifs at hclosed with hcond
  · have hres := hscan_get m (negInv x m) hi (decide ((x * negInv x m + 1) % m = 0)) (38 / g)
      hclosed h hh_pos hh_le
    rw [← hEh] at hres
    rcases hres with h4 | hbit | ⟨hinv, hout⟩
    · exact absurd hE4 h4
    · exact hbit
    · exfalso
      simp only [decide_eq_true_eq] at hinv
      have hm_pos : 0 < m := by omega
      have hmdvd : m ∣ x * r + h := by
        have h1 : g * m ∣ g * (x * r + h) := by
          have hgm : g * m = s := Nat.mul_div_cancel' hgs
          have hgx : g * x = 2 * b := Nat.mul_div_cancel' hgb
          rw [hgm, mul_add, ← mul_assoc, hgx, ← hEh]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
      have hr_mod : r % m = (negInv x m * h) % m := by
        set k := negInv x m
        have hk1 : m ∣ x * k + 1 := Nat.dvd_of_mod_eq_zero hinv
        have hsum : m ∣ k * (x * r + h) := dvd_mul_of_dvd_right hmdvd k
        have heq : k * (x * r + h) + r = (x * k + 1) * r + k * h := by ring
        have hd1 : m ∣ (x * k + 1) * r := dvd_mul_of_dvd_left hk1 r
        have hmod1 : (k * (x * r + h) + r) % m = r % m := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hsum, zero_add, Nat.mod_mod]
        have hmod2 : ((x * k + 1) * r + k * h) % m = (k * h) % m := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd1, zero_add, Nat.mod_mod]
        rw [← hmod1, heq, hmod2]
      exact residueOut_sound hm_pos hlo hr_hi hr_mod hout
  · have hres := hscan_get m 0 hi false (38 / g) hclosed h hh_pos hh_le
    rw [← hEh] at hres
    rcases hres with h4 | hbit | ⟨hf, _⟩
    · exact absurd hE4 h4
    · exact hbit
    · simp at hf

private lemma checkPowK1_sound {b s p E : ℕ} (hp : 0 < p)
    (hn : b * p ^ e < LIMIT) (hab : 2 * (b * p ^ e) < s * sigma 1 (p ^ e))
    (hprev : ∀ j < e, s * sigma 1 (p ^ j) < 2 * (b * p ^ j))
    (hpr : p.Prime) :
    ∀ {fuel j}, j ≤ e →
      checkPowK1 b s p E fuel (p ^ j) (sigma 1 (p ^ j)) = true →
      s * sigma 1 (p ^ e) ≠ 2 * (b * p ^ e) + E := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [checkPowK1] at h
  | succ fuel ih =>
    intro j hj hck
    simp only [checkPowK1] at hck
    have hsz : ¬ LIMIT ≤ b * p ^ j := by
      have := (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp hj)).trans_lt hn
      omega
    simp only [hsz, ↓reduceIte] at hck
    rcases lt_or_eq_of_le hj with hlt | rfl
    · have hnot : ¬ 2 * b * p ^ j ≤ s * sigma 1 (p ^ j) := by
        have := hprev j hlt; linarith only [this]
      simp only [hnot, ↓reduceIte] at hck
      have hpow_next : p ^ j * p = p ^ (j + 1) := (pow_succ p j).symm
      have hsig_next : sigma 1 (p ^ j) + p ^ (j + 1) = sigma 1 (p ^ (j + 1)) := by
        rw [sigma_one_apply_prime_pow hpr, sigma_one_apply_prime_pow hpr,
            Finset.sum_range_succ (fun x => p ^ x) (j + 1)]
      rw [hpow_next, hsig_next] at hck
      exact ih (by omega) hck
    · have hge : 2 * b * p ^ j ≤ s * sigma 1 (p ^ j) := by linarith only [hab]
      simp only [hge, ↓reduceIte, decide_eq_true_eq] at hck
      intro heq
      exact hck (by linarith only [heq])

private lemma checkK1_sound {b s p p0 e E : ℕ} {bits : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hp0 : p0 ≤ p)
    (hp11 : 11 ≤ p0) (hdefb : s < 2 * b)
    (hn : b * p ^ e < LIMIT) (hab : 2 * (b * p ^ e) < s * sigma 1 (p ^ e))
    (hprev : ∀ j < e, s * sigma 1 (p ^ j) < 2 * (b * p ^ j))
    (hE38 : E ≤ 38) (hE4 : E % 4 = 2)
    (hEq : s * sigma 1 (p ^ e) = 2 * (b * p ^ e) + E)
    (hck : checkK1 b s p0 bits = true) :
    bits.testBit E = true := by
  have hEmem : E ∈ ([2, 6, 10, 14, 18, 22, 26, 30, 34, 38] : List ℕ) := by
    have : E = 2 ∨ E = 6 ∨ E = 10 ∨ E = 14 ∨ E = 18 ∨ E = 22 ∨ E = 26 ∨ E = 30 ∨ E = 34 ∨ E = 38 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  simp only [checkK1, List.all_eq_true] at hck
  have hckE := hck E hEmem
  unfold checkK1E at hckE
  by_cases hbit : bits.testBit E = true
  · exact hbit
  · exfalso
    simp only [Bool.eq_false_iff.mpr hbit, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hckE
    set d := 2 * b - s
    have hd_pos : 0 < d := by omega
    have hds : d + s = 2 * b := Nat.sub_add_cancel hdefb.le
    by_cases he1 : e = 1
    · subst he1
      rw [pow_one] at hn hab hEq
      rw [sigma_one_prime hp] at hab hEq
      have hdp : d * p = s - E := by
        have h1 : s * (p + 1) = 2 * (b * p) + E := hEq
        have h2 : d * p + s * p = 2 * b * p := by rw [← add_mul, hds]
        have h3 : d * p + E = s := by nlinarith only [h1, h2]
        omega
      have hEs : E < s := by
        have : 0 < d * p := Nat.mul_pos hd_pos hp.pos
        omega
      have hmod0 : (s - E) % d = 0 := by rw [← hdp, Nat.mul_mod_right]
      have hpeq : (s - E) / d = p := by rw [← hdp, Nat.mul_div_cancel_left p hd_pos]
      have hok1 := hckE.1
      simp only [hEs, decide_true, hmod0, beq_self_eq_true, and_self, ↓reduceIte,
        hpeq, decide_eq_true_eq] at hok1
      have h2ne : p % 2 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      have h3ne : p % 3 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      rcases hok1 with h1 | h2 | h3 | h4 <;> omega
    · have he2 : 2 ≤ e := by omega
      have hprev1 := hprev 1 (by omega)
      rw [pow_one, sigma_one_prime hp] at hprev1
      have hlow : s < d * p := by
        have h2 : d * p + s * p = 2 * b * p := by rw [← add_mul, hds]
        nlinarith only [hprev1, h2]
      have hhigh : d * p < 2 * b := by
        have h1 : sigma 1 (p ^ e) * (p - 1) < p ^ e * p := sigma_prime_pow_mul_pred_lt hp e
        have hs_pos : 0 < s := by
          by_contra! hs0
          have hs' : s = 0 := by omega
          rw [hs', zero_mul] at hab
          omega
        have h2 : 2 * b * p ^ e * (p - 1) < s * (p ^ e * p) := by
          have hm1 := Nat.mul_lt_mul_of_pos_right hab (show 0 < p - 1 by have := hp.two_le; omega)
          have hm2 := Nat.mul_lt_mul_of_pos_left h1 hs_pos
          nlinarith only [hm1, hm2]
        have h3 : 2 * b * (p - 1) * p ^ e < s * p * p ^ e := by linarith only [h2]
        have h4 := Nat.lt_of_mul_lt_mul_right h3
        have h5 : 2 * b * (p - 1) + 2 * b = 2 * b * p := by
          rw [← mul_add_one, Nat.sub_add_cancel hp.one_lt.le]
        have h6 : d * p + s * p = 2 * b * p := by rw [← add_mul, hds]
        omega
      have hp2_eq : s / d + 1 = p := by
        have hlo' : s / d < p := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm]; exact hlow)
        have hhi' : p - 1 ≤ s / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by
          have hp1 : (p - 1) * d + d = p * d := by
            rw [← add_one_mul, Nat.sub_add_cancel hp.one_lt.le]
          nlinarith only [hhigh, hds, hp1])
        omega
      have hok2 := hckE.2
      rw [hp2_eq] at hok2
      have hnot_lt : ¬ p < p0 := by omega
      have hnot_big : ¬ LIMIT ≤ b * (p * p) := by
        have h1 : p * p ≤ p ^ e := by rw [← sq]; exact Nat.pow_le_pow_right hp.pos he2
        have h2 := (Nat.mul_le_mul_left b h1).trans_lt hn
        omega
      simp only [hnot_lt, hnot_big, Bool.or_self, decide_false, Bool.false_eq_true, ↓reduceIte] at hok2
      have hpow2 : p * p = p ^ 2 := (sq p).symm
      have hsig2 : 1 + p + p ^ 2 = sigma 1 (p ^ 2) := by
        rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.range_one, Finset.sum_singleton, pow_zero, pow_one]
      rw [hpow2, hsig2] at hok2
      exact checkPowK1_sound hp.pos hn hab hprev hp he2 hok2 hEq

private lemma checkExps_small_sound {b s p mpRem : ℕ} {base : Low} {cont : ℕ → ℕ → Low → Bool}
    (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) (hsz : b * p ^ e * mpRem < LIMIT) :
    ∀ {efuel j}, 1 ≤ j → j ≤ e →
      checkExps cont p mpRem b s base efuel j (p ^ j) (sigma 1 (p ^ j)) = true →
      cont (b * p ^ e) (s * sigma 1 (p ^ e)) (lowExtend p e base) = true := by
  intro efuel
  induction efuel with
  | zero => intro _ _ _ h; simp [checkExps] at h
  | succ efuel ih =>
    intro j hj hje hck
    simp only [checkExps] at hck
    have hbp : ¬ LIMIT ≤ b * p ^ j * mpRem := by
      have hpow := Nat.pow_le_pow_right hp.pos hje
      have hle := Nat.mul_le_mul_right mpRem (Nat.mul_le_mul_left b hpow)
      omega
    simp only [hbp, ↓reduceIte, Bool.and_eq_true] at hck
    rcases eq_or_lt_of_le hje with rfl | hlt
    · exact hck.1
    · have hpow_next : p ^ j * p = p ^ (j + 1) := (pow_succ p j).symm
      have hsig_next : sigma 1 (p ^ j) + p ^ (j + 1) = sigma 1 (p ^ (j + 1)) := by
        rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
            Finset.sum_range_succ (fun x => p ^ x) (j + 1)]
      have h2 := hck.2
      rw [hpow_next, hsig_next] at h2
      exact ih (by omega) (by omega) h2

private lemma verifySmall_sound (fuel : ℕ) :
    ∀ (k idx b : ℕ) (L : List ℕ) (a : ℕ → ℕ) (low : Low),
      verifySmall fuel k idx b (sigma 1 b) low = true →
      L.length = k → 1 ≤ k → k ≤ 9 →
      L.Pairwise (· < ·) →
      (∀ p ∈ L, p.Prime ∧ b.Coprime p) →
      (∀ p ∈ L, 1 ≤ a p) →
      (∀ p, L.head? = some p → primeAt idx ≤ p) →
      (k = 9 → L.head? = some 11) →
      0 < b → LowValid b low →
      b * prodPow L a < LIMIT →
      (b * prodPow L a).Abundant →
      (∀ d ∈ (b * prodPow L a).properDivisors, d.Deficient) →
      sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a) ≤ 38 →
      (sigma 1 (b * prodPow L a) - 2 * (b * prodPow L a)) % 4 = 2 →
      (b * prodPow L a).Pseudoperfect := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [verifySmall] at h
  | succ fuel ih =>
    intro k idx b L a low hck hlen hk hk9le hpair hpr ha hhead hk9 hb hlow hlim hab hprim hE38 hE4
    set r := prodPow L a
    set n := b * r
    have hcop_br : b.Coprime r := by
      dsimp only [r, prodPow]
      clear ih hck hlen hk hk9le hpair ha hhead hk9 hlow hlim hab hprim hE38 hE4
      induction L with
      | nil => simp
      | cons p L' ihL =>
        rw [List.map_cons, List.prod_cons]
        exact ((hpr p (by simp)).2.pow_right (a p)).mul_right
          (ihL (fun q hq => hpr q (by simp [hq])))
    have hsig_r : sigma 1 r = prodSig L a := by
      dsimp only [r, prodPow, prodSig]
      clear ih hck hlen hk hk9le hhead hk9 hlow hlim hab hprim hE38 hE4 hcop_br
      induction L with
      | nil => simp
      | cons p L' ihL =>
        have hpair' := List.pairwise_cons.mp hpair
        have hp := (hpr p (by simp)).1
        have hcop_p : Nat.Coprime (p ^ a p) (List.map (fun q => q ^ a q) L').prod := by
          refine Nat.Coprime.pow_left (a p) ?_
          have hcop_all : ∀ (qs : List ℕ), (∀ q ∈ qs, p < q ∧ q.Prime) →
              Nat.Coprime p (qs.map (fun q => q ^ a q)).prod := by
            intro qs
            induction qs with
            | nil => intro _; simp
            | cons q qs ihq =>
              intro hq'
              rw [List.map_cons, List.prod_cons]
              have ⟨hlt, hq⟩ := hq' q (by simp)
              have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)
              exact (hcpq.pow_right (a q)).mul_right (ihq (fun x hx => hq' x (by simp [hx])))
          exact hcop_all L' (fun q hq => ⟨hpair'.1 q hq, (hpr q (by simp [hq])).1⟩)
        rw [List.map_cons, List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hcop_p,
            List.map_cons, List.prod_cons,
            ihL hpair'.2 (fun q hq => hpr q (by simp [hq])) (fun q hq => ha q (by simp [hq]))]
    have hsig_n : sigma 1 n = sigma 1 b * prodSig L a := by
      rw [← hsig_r]; exact isMultiplicative_sigma.map_mul_of_coprime hcop_br
    have hLne : L ≠ [] := by intro h; simp [h] at hlen; omega
    have hr_gt1 : 1 < r := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons p L' =>
        have hp := (hpr p (by simp)).1
        have hap := ha p (by simp)
        have hpos' := prodPow_pos L' a (fun q hq => (hpr q (by simp [hq])).1)
        have hp1 : 1 < p ^ a p := one_lt_pow₀ hp.one_lt (by omega)
        dsimp only [r, prodPow]
        dsimp only [prodPow] at hpos'
        rw [List.map_cons, List.prod_cons]
        nlinarith only [hp1, hpos']
    have hb_prop : b ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨dvd_mul_right b r, lt_mul_of_one_lt_right hb hr_gt1⟩
    have hdef_b : sigma 1 b < 2 * b := deficient_sigma hb.ne' (hprim b hb_prop)
    have hnot_def : ¬ 2 * b ≤ sigma 1 b := by omega
    simp only [verifySmall, hnot_def, ↓reduceIte] at hck
    by_cases hidx : idx + k > 21
    · simp [hidx] at hck
    simp only [hidx, ↓reduceIte] at hck
    have ⟨hwin1, hwin2⟩ := list_ge_window L a idx hpair (fun p hp => (hpr p hp).1) ha
      (by omega) hhead
    have hwin2' := hwin2 hLne
    rw [hlen] at hwin1 hwin2'
    by_cases hbr1 : LIMIT ≤ b * windowProd idx k
    · exfalso
      have hmul := Nat.mul_le_mul_left b hwin1
      dsimp only [n, r] at hlim
      omega
    simp only [hbr1, ↓reduceIte] at hck
    have hab_n : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab
    by_cases hbr2 : sigma 1 b * windowProd idx k ≤ 2 * b * windowPredProd idx k
    · exfalso
      have h1 : sigma 1 n * windowPredProd idx k < sigma 1 b * windowProd idx k * r := by
        rw [hsig_n]
        have hs_pos : 0 < sigma 1 b := by
          have := sigma_eq_properSum_add_self b; omega
        have hm := Nat.mul_lt_mul_of_pos_left hwin2' hs_pos
        linarith only [hm]
      have h2 : sigma 1 b * windowProd idx k * r ≤ 2 * n * windowPredProd idx k := by
        have hm := Nat.mul_le_mul_right r hbr2
        dsimp only [n]; linarith only [hm]
      have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
      omega
    simp only [hbr2, ↓reduceIte] at hck
    set E := sigma 1 n - 2 * n
    have hE_eq : sigma 1 n = 2 * n + E := (Nat.add_sub_cancel' hab_n.le).symm
    have hpseudo_of_bit : low.bits.testBit E = true → n.Pseudoperfect := fun hbit => by
      obtain ⟨T, hT, hsum⟩ := hlow.2.2 E hE38 hbit
      have hsub : T ⊆ n.properDivisors := by
        intro d hd
        have hd_b : d ∣ b := hlow.2.1 d (List.mem_toFinset.mp (hT hd))
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd_b r,
          lt_of_le_of_lt (Nat.le_of_dvd hb hd_b) (lt_mul_of_one_lt_right hb hr_gt1)⟩
      exact pseudoOfExcess (Nat.mul_pos hb (by omega)) hsub hsum hE_eq
    by_cases hcl : closed b (sigma 1 b) (windowProd idx k) low = true
    · have hs_pos : 0 < sigma 1 b := by have := sigma_eq_properSum_add_self b; omega
      have hdvd : sigma 1 b ∣ 2 * b * r + E := by
        have : 2 * b * r + E = sigma 1 b * prodSig L a := by
          dsimp only [n] at hE_eq; rw [← hsig_n]; linarith only [hE_eq]
        rw [this]
        exact dvd_mul_right _ _
      exact hpseudo_of_bit (closed_sound hwin1 hlim hb hs_pos hE38 hE4 hdvd hcl)
    simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hck
    by_cases hk1 : k = 1
    · subst hk1
      simp only [beq_self_eq_true, ↓reduceIte] at hck
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
      have ⟨hp, hcop_p⟩ := hpr p (by simp)
      have hap := ha p (by simp)
      have hp0 := hhead p rfl
      have hp11 := primeAt_ge_eleven idx (Finset.mem_range.mpr (by omega))
      have hn_eq : n = b * p ^ a p := by dsimp only [n, r, prodPow]; simp
      have hsig_n' : sigma 1 (b * p ^ a p) = sigma 1 b * sigma 1 (p ^ a p) :=
        isMultiplicative_sigma.map_mul_of_coprime (hcop_p.pow_right (a p))
      rw [hn_eq] at hlim hab_n hE_eq hprim
      have hprev : ∀ j < a p, sigma 1 b * sigma 1 (p ^ j) < 2 * (b * p ^ j) := by
        intro j hj
        have hmem : b * p ^ j ∈ (b * p ^ a p).properDivisors :=
          Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow p hj.le),
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt hj) hb⟩
        have hd := deficient_sigma (Nat.mul_pos hb (pow_pos hp.pos j)).ne' (hprim _ hmem)
        rwa [isMultiplicative_sigma.map_mul_of_coprime (hcop_p.pow_right j)] at hd
      have hbit := checkK1_sound hp hap hp0 hp11 hdef_b hlim
        (by rwa [hsig_n'] at hab_n) hprev hE38 hE4 (by rw [← hsig_n']; exact hE_eq) hck
      exact hpseudo_of_bit hbit
    · have hk1b : (k == 1) = false := beq_false_of_ne hk1
      simp only [hk1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
      cases L with
      | nil => exact absurd rfl hLne
      | cons p L' =>
        have ⟨hp, hcop_p⟩ := hpr p (by simp)
        have hap := ha p (by simp)
        have hp_ge := hhead p rfl
        have hidx20 : idx < 20 := by omega
        rcases eq_or_lt_of_le hp_ge with hpeq | hpgt
        · have hL'_len : L'.length = k - 1 := by simp only [List.length_cons] at hlen; omega
          have hL'_pair := (List.pairwise_cons.mp hpair).2
          have hL'_pr : ∀ q ∈ L', q.Prime ∧ (b * p ^ a p).Coprime q := by
            intro q hq
            have ⟨hq_pr, hq_cb⟩ := hpr q (by simp [hq])
            have hpq : p < q := (List.pairwise_cons.mp hpair).1 q hq
            have hcpq : (p ^ a p).Coprime q :=
              ((Nat.coprime_primes hp hq_pr).mpr (Nat.ne_of_lt hpq)).pow_left (a p)
            exact ⟨hq_pr, hq_cb.mul_left hcpq⟩
          have hL'_a : ∀ q ∈ L', 1 ≤ a q := fun q hq => ha q (by simp [hq])
          have hL'_head : ∀ q, L'.head? = some q → primeAt (idx + 1) ≤ q := by
            intro q hq
            have hq_mem := List.mem_of_head? hq
            have hpq := (List.pairwise_cons.mp hpair).1 q hq_mem
            exact primeAt_next_of_gt hidx20 (hpr q (by simp [hq_mem])).1 (hpeq ▸ hpq)
          have hwin' := (list_ge_window L' a (idx + 1) hL'_pair
            (fun q hq => (hpr q (by simp [hq])).1) hL'_a (by omega) hL'_head).1
          rw [hL'_len] at hwin'
          have hsz : b * p ^ a p * windowProd (idx + 1) (k - 1) < LIMIT := by
            have h1 : b * p ^ a p * windowProd (idx + 1) (k - 1) ≤
                b * (p ^ a p * prodPow L' a) := by
              calc b * p ^ a p * windowProd (idx + 1) (k - 1)
                  ≤ b * p ^ a p * prodPow L' a := Nat.mul_le_mul_left _ hwin'
                _ = b * (p ^ a p * prodPow L' a) := by ring
            have h2 : b * (p ^ a p * prodPow L' a) = n := by
              dsimp only [n, r, prodPow]; rw [List.map_cons, List.prod_cons]
            omega
          have hce : checkExps (verifySmall fuel (k - 1) (idx + 1)) p
              (windowProd (idx + 1) (k - 1)) b (sigma 1 b) low 20 1
              (p ^ 1) (sigma 1 (p ^ 1)) = true := by
            have h0 := hck.1
            rw [hpeq] at h0
            have hs1 : sigma 1 (p ^ 1) = 1 + p := by rw [pow_one, sigma_one_prime hp]; omega
            rw [hs1, pow_one]
            exact h0
          have hv := checkExps_small_sound hp (a p) hap hsz le_rfl hap hce
          have hsig_bp : sigma 1 (b * p ^ a p) = sigma 1 b * sigma 1 (p ^ a p) :=
            isMultiplicative_sigma.map_mul_of_coprime (hcop_p.pow_right (a p))
          rw [← hsig_bp] at hv
          have heq_n : b * p ^ a p * prodPow L' a = n := by
            dsimp only [n, r, prodPow]; rw [List.map_cons, List.prod_cons]; ring
          have hres := ih (k - 1) (idx + 1) (b * p ^ a p) L' a (lowExtend p (a p) low) hv
            hL'_len (by omega) (by omega) hL'_pair hL'_pr hL'_a hL'_head (fun h => by omega)
            (Nat.mul_pos hb (pow_pos hp.pos _)) (lowExtend_valid hp hcop_p hlow)
            (by rw [heq_n]; exact hlim) (by rw [heq_n]; exact hab)
            (by rw [heq_n]; exact hprim) (by rw [heq_n]; exact hE38) (by rw [heq_n]; exact hE4)
          rwa [heq_n] at hres
        · by_cases hk9' : k = 9
          · exfalso
            have h11 := hk9 hk9'
            simp only [List.head?_cons, Option.some.injEq] at h11
            have hge11 := primeAt_ge_eleven idx (Finset.mem_range.mpr (by omega))
            omega
          · have hk9b : (k == 9) = false := beq_false_of_ne hk9'
            have hck2 := hck.2
            simp only [hk9b, Bool.false_eq_true, ↓reduceIte] at hck2
            have hp_next := primeAt_next_of_gt hidx20 hp hpgt
            have hhead' : ∀ q, (p :: L').head? = some q → primeAt (idx + 1) ≤ q := by
              intro q hq
              simp only [List.head?_cons, Option.some.injEq] at hq
              subst hq
              exact hp_next
            exact ih k (idx + 1) b (p :: L') a low hck2 hlen hk hk9le hpair hpr ha hhead'
              (fun h => absurd h hk9') hb hlow hlim hab hprim hE38 hE4

/- Section 6: Lifting through extra prime powers and the largest prime p9 -/

private lemma lift_extra_powers (m0 : ℕ)
    (hsub_cov : ∀ q, q.Prime → q ∣ m0 →
      q ≠ 3 → 11 ≤ q ∧ q ≤ 700 ∧ (m0 / q).Coprime q ∧ Covers (m0 / q).divisors 175 875) :
    ∀ (t : ℕ), 0 < t → (∀ q, q.Prime → q ∣ t → q ∣ m0 ∧ q ≠ 3) →
      Covers m0.properDivisors 39 (sigma 1 m0 - m0 - 39) →
      2619000 ≤ sigma 1 m0 - m0 →
      m0 ≤ 2 * (sigma 1 m0 - m0) →
      Covers (m0 * t).properDivisors 39 (sigma 1 (m0 * t) - m0 * t - 39) ∧
      2619000 ≤ sigma 1 (m0 * t) - m0 * t ∧
      m0 * t ≤ 2 * (sigma 1 (m0 * t) - m0 * t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht0 hprime_dvd hcov0 hbig0 hrat0
    by_cases ht1 : t = 1
    · subst ht1; simpa using ⟨hcov0, hbig0, hrat0⟩
    · obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd ht1
      obtain ⟨t', rfl⟩ := hqt
      have ht'0 : 0 < t' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ht0; omega
      have ht'_lt : t' < q * t' := lt_mul_of_one_lt_left ht'0 hq.one_lt
      have hsub_t' : ∀ r, r.Prime → r ∣ t' → r ∣ m0 ∧ r ≠ 3 := fun r hr hrt =>
        hprime_dvd r hr (dvd_mul_of_dvd_right hrt q)
      obtain ⟨hcov1, hbig1, hrat1⟩ := ih t' ht'_lt ht'0 hsub_t' hcov0 hbig0 hrat0
      have ⟨hqm0, hqne3⟩ := hprime_dvd q hq (dvd_mul_right q t')
      obtain ⟨hq11, hqle, hcop_m0q, hcovW0⟩ := hsub_cov q hq hqm0 hqne3
      have hA0 : m0 * t' ≠ 0 := by
        intro h; rw [h] at hbig1; simp at hbig1
      let v := (m0 * t').factorization q
      let W := (m0 * t') / q ^ v
      have hW0 : W ≠ 0 := (Nat.ordCompl_pos q hA0).ne'
      have hcop : W.Coprime q := (Nat.coprime_ordCompl hq hA0).symm
      have hv1 : 1 ≤ v := hq.factorization_pos_of_dvd hA0 (dvd_mul_of_dvd_left hqm0 t')
      have hA_eq : m0 * t' = W * q ^ v := by
        rw [mul_comm W]; exact (Nat.ordProj_mul_ordCompl_eq_self (m0 * t') q).symm
      have hAq_eq : m0 * (q * t') = W * q ^ (v + 1) := by
        calc m0 * (q * t') = (m0 * t') * q := by ring
          _ = W * q ^ v * q := by rw [hA_eq]
          _ = W * q ^ (v + 1) := by rw [pow_succ]; ring
      have hm0q_dvd_W : m0 / q ∣ W := by
        have h1 : m0 / q ∣ m0 * t' := dvd_mul_of_dvd_left (Nat.div_dvd_of_dvd hqm0) t'
        rw [hA_eq] at h1
        exact (hcop_m0q.pow_right v).dvd_of_dvd_mul_right h1
      have hcovW : Covers W.divisors 175 875 :=
        covers_mono (Nat.divisors_subset_of_dvd hW0 hm0q_dvd_W) hcovW0
      rw [hA_eq] at hcov1 hbig1 hrat1
      rw [hAq_eq]
      exact lift_same_prime hW0 hq hcop hq11 hqle hv1 hcov1 hbig1 hrat1 hcovW

private lemma lift_last_prime {m p e : ℕ}
    (hp : p.Prime) (hcop : m.Coprime p) (he : 1 ≤ e) (hp41 : 41 ≤ p)
    (hm_ge : 10 ^ 11 ≤ m) (hlim : m * p ^ e < LIMIT)
    (hab : (m * p ^ e).Abundant)
    (hprim : ∀ d ∈ (m * p ^ e).properDivisors, d.Deficient)
    (hcov_m : Covers m.properDivisors 39 (sigma 1 m - m - 39))
    (hE39 : 39 ≤ sigma 1 (m * p ^ e) - 2 * (m * p ^ e)) :
    (m * p ^ e).Pseudoperfect := by
  set n := m * p ^ e
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := Nat.mul_pos hm0 (pow_pos hp.pos e)
  have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hm_prop : m ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, lt_mul_of_one_lt_right hm0 hpe_gt1⟩
  have hdef_m : sigma 1 m < 2 * m := deficient_sigma hm0.ne' (hprim m hm_prop)
  have hab_n : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab
  have hsig_n : sigma 1 n = sigma 1 m * sigma 1 (p ^ e) :=
    isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)
  -- E < sigma 1 m from deficiency of n / p
  have hE_lt_sigm : sigma 1 n - 2 * n < sigma 1 m := by
    obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    have hdiv_mem : m * p ^ k ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left m (pow_dvd_pow p (by omega)),
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt (by omega)) hm0⟩
    have hdef_prev := deficient_sigma (Nat.mul_pos hm0 (pow_pos hp.pos k)).ne' (hprim _ hdiv_mem)
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right k)] at hdef_prev
    have hq_rec : sigma 1 (p ^ e) = p * sigma 1 (p ^ k) + 1 := by
      rw [hk, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
          Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp_rw [pow_succ']
    have hn_eq : n = p * (m * p ^ k) := by dsimp only [n]; rw [hk, pow_succ]; ring
    have h1 : sigma 1 n = p * (sigma 1 m * sigma 1 (p ^ k)) + sigma 1 m := by
      rw [hsig_n, hq_rec]; ring
    have hsub : (sigma 1 n - 2 * n) + 2 * n = sigma 1 n := Nat.sub_add_cancel hab_n.le
    have hp_pos := hp.pos
    nlinarith only [h1, hdef_prev, hn_eq, hab_n, hsub, hp_pos]
  have hEn : sigma 1 n - 2 * n < n := by
    have h1 : sigma 1 m < 2 * m := hdef_m
    have h2 : 2 * m < m * p ^ e := by
      have : 2 < p ^ e := lt_of_lt_of_le (by omega : 2 < p) (Nat.le_self_pow (by omega) p)
      nlinarith only [this, hm0]
    omega
  -- Deficit bound: 2 * m * (p - 1) < sigma 1 m * p
  have hpref : 2 * m * (p - 1) < sigma 1 m * p := by
    have h1 := sigma_prime_pow_mul_pred_lt hp e
    have hs_pos : 0 < sigma 1 m := by have := sigma_eq_properSum_add_self m; omega
    have h2 : 2 * m * (p - 1) * p ^ e < sigma 1 m * p * p ^ e := by
      have hm1 := Nat.mul_lt_mul_of_pos_right hab_n (show 0 < p - 1 by omega)
      have hm2 := Nat.mul_lt_mul_of_pos_left h1 hs_pos
      rw [hsig_n] at hm1
      dsimp only [n] at hm1
      nlinarith only [hm1, hm2]
    exact Nat.lt_of_mul_lt_mul_right h2
  set d := 2 * m - sigma 1 m
  have hdp : d * p < 2 * m := by
    have hds : d + sigma 1 m = 2 * m := Nat.sub_add_cancel hdef_m.le
    have h1 : 2 * m * (p - 1) + 2 * m = 2 * m * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have h2 : d * p + sigma 1 m * p = 2 * m * p := by rw [← add_mul, hds]
    omega
  have h39m : 39 * m < 41 * (sigma 1 m - m) := by
    have h1 : 40 * p ≤ 41 * (p - 1) := by
      have : 41 * (p - 1) + 41 = 41 * p := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have h2 : 80 * m * p < 41 * sigma 1 m * p := by
      have hm1 := Nat.mul_le_mul_left (2 * m) h1
      have hm2 := Nat.mul_lt_mul_of_pos_left hpref (by decide : 0 < 41)
      nlinarith only [hm1, hm2]
    have h3 : 80 * m < 41 * sigma 1 m := Nat.lt_of_mul_lt_mul_right h2
    have hm_le : m ≤ sigma 1 m := by have := sigma_eq_properSum_add_self m; omega
    omega
  have hp_le : p ≤ 10 ^ 10 := by
    have h1 : m * p ≤ n := Nat.mul_le_mul_left m (Nat.le_self_pow (by omega) p)
    have h2 : 10 ^ 11 * p ≤ m * p := Nat.mul_le_mul_right p hm_ge
    unfold LIMIT at hlim
    omega
  have hSm_big : 9 * 10 ^ 10 ≤ sigma 1 m - m := by
    clear * - hm_ge h39m; omega
  have hdiv_sub : m.properDivisors ⊆ n.divisors :=
    (Nat.properDivisors_subset_divisors).trans (Nat.divisors_subset_of_dvd hn0.ne' (dvd_mul_right m _))
  have hm_mem_n : m ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right m _, hn0.ne'⟩
  have hp_mem_n : p ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m, hn0.ne'⟩
  have hcov_n : Covers n.divisors 39 (sigma 1 m) := by
    by_cases hcase : d + 78 ≤ p
    · -- Case A: d + 78 ≤ p, use m.properDivisors, insert p, insert m, insert p (insert m ...)
      have hp_nmem_m : p ∉ m.properDivisors := fun hm =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_properDivisors.mp hm).1 dvd_rfl)
      have hm_nmem_m : m ∉ m.properDivisors := fun hm =>
        lt_irrefl m (Nat.mem_properDivisors.mp hm).2
      have h1 : Covers (insert p m.properDivisors) 39 (sigma 1 m - m - 39 + p) :=
        covers_insert hcov_m hp_nmem_m (by clear * - hp_le hSm_big; omega)
      have h2 : Covers (insert m m.properDivisors) (m + 39) (sigma 1 m - 39) := by
        intro x hx1 hx2
        obtain ⟨T, hT, hsum⟩ := hcov_m (x - m) (by clear * - hx1; omega)
          (by clear * - hx2 hSm_big; omega)
        have hmT : m ∉ T := fun hm => hm_nmem_m (hT hm)
        refine ⟨insert m T, Finset.insert_subset_insert m hT, ?_⟩
        rw [Finset.sum_insert hmT, hsum]; simp only [id_eq]; omega
      have hp_nmem_m2 : p ∉ insert m m.properDivisors := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun h => ?_, hp_nmem_m⟩
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (h ▸ dvd_rfl) dvd_rfl)
      have h3 : Covers (insert p (insert m m.properDivisors)) (m + 39) (sigma 1 m - 39 + p) :=
        covers_insert h2 hp_nmem_m2 (by clear * - hp_le hSm_big; omega)
      have h1n : Covers n.divisors 39 (sigma 1 m - m - 39 + p) :=
        covers_mono (Finset.insert_subset hp_mem_n hdiv_sub) h1
      have h3n : Covers n.divisors (m + 39) (sigma 1 m - 39 + p) :=
        covers_mono (Finset.insert_subset hp_mem_n (Finset.insert_subset hm_mem_n hdiv_sub)) h3
      have hall := covers_union h1n h3n (by clear * - hcase hdef_m hSm_big; omega)
      exact covers_subinterval le_rfl (by clear * - hp41 hSm_big; omega) hall
    · -- Case B: p < d + 78, so (p + 2) * 39 ≤ sigma 1 m - m + 1, use m.properDivisors ⊔ p • m.properDivisors
      have hpl : p < d + 78 := by omega
      have hgap : 39 + p * 39 ≤ (sigma 1 m - m - 39) + 1 := by
        by_contra! hgt
        have hp2 : p * p < 2 * m + 78 * p := by
          have h1 : p * p < p * (d + 78) := Nat.mul_lt_mul_of_pos_left hpl hp.pos
          nlinarith only [h1, hdp]
        have hm_bd : m < 41 * (p + 2) := by
          have h1 : sigma 1 m - m < 39 * (p + 2) := by clear * - hgt hSm_big; omega
          have h2 : 39 * m < 41 * (39 * (p + 2)) := lt_of_lt_of_le h39m (Nat.mul_le_mul_left 41 h1.le)
          have h3 : 39 * m < 39 * (41 * (p + 2)) := by linarith only [h2]
          exact Nat.lt_of_mul_lt_mul_left h3
        have hp_lt_m : p < m := by clear * - hp_le hm_ge; omega
        nlinarith only [hp2, hm_bd, hm_ge, hp_lt_m]
      have hdisj : Disjoint m.properDivisors (m.properDivisors.image (p * ·)) :=
        disjoint_coprime_image hp hcop (fun x hx => (Nat.mem_properDivisors.mp hx).1)
      have hsc : Covers (m.properDivisors ∪ m.properDivisors.image (p * ·))
          (39 + p * 39) ((sigma 1 m - m - 39) + p * (sigma 1 m - m - 39)) :=
        covers_scale_union hdisj hcov_m hcov_m hp.pos (by clear * - hp_le hSm_big; omega)
          (by clear * - hSm_big; omega)
      have himg_sub : m.properDivisors.image (p * ·) ⊆ n.divisors := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hyd : y ∣ m := (Nat.mem_properDivisors.mp hy).1
        refine Nat.mem_divisors.mpr ⟨?_, hn0.ne'⟩
        rw [mul_comm p y]
        exact Nat.mul_dvd_mul hyd (dvd_pow_self p (by omega))
      have hun := covers_union (covers_mono hdiv_sub hcov_m)
        (covers_mono (Finset.union_subset hdiv_sub himg_sub) hsc) hgap
      have hhi : sigma 1 m ≤ (sigma 1 m - m - 39) + p * (sigma 1 m - m - 39) := by
        have hm_le : m ≤ sigma 1 m := by have := sigma_eq_properSum_add_self m; omega
        have hSm : (sigma 1 m - m - 39) + 39 = sigma 1 m - m := by clear * - hSm_big; omega
        have hS39 : (sigma 1 m - m) + m = sigma 1 m := Nat.sub_add_cancel hm_le
        nlinarith only [h39m, hp41, hSm_big, hSm, hS39]
      exact covers_subinterval le_rfl hhi hun
  obtain ⟨T, hT, hsum⟩ := hcov_n (sigma 1 n - 2 * n) hE39 hE_lt_sigm.le
  exact pseudoOfDivisorsSubset hn0 hEn hT hsum (Nat.add_sub_cancel' hab_n.le).symm

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {xs : List ℕ}, q ∣ xs.prod → ∃ r ∈ xs, q ∣ r
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hq.two_le; omega)
  | x :: xs, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨x, by simp, h1⟩
    · obtain ⟨r, hr, hdr⟩ := prime_dvd_list_prod hq h2
      exact ⟨r, by simp [hr], hdr⟩

private lemma not_prime_sq_dvd_pairwise_prod {r : ℕ} (hr : r.Prime) :
    ∀ {xs : List ℕ}, xs.Pairwise (· < ·) → (∀ x ∈ xs, x.Prime) → ¬ r * r ∣ xs.prod
  | [], _, _, hrr => by
    simp only [List.prod_nil] at hrr
    have hle := Nat.le_of_dvd (by decide) hrr
    have h2 := hr.two_le
    nlinarith only [hle, h2]
  | x :: xs, hpx, hprx, hrr => by
    have hpx' := List.pairwise_cons.mp hpx
    have hx := hprx x (by simp)
    rw [List.prod_cons] at hrr
    by_cases hrx : r = x
    · subst hrx
      have hdxs : r ∣ xs.prod := (Nat.mul_dvd_mul_iff_left hr.pos).mp hrr
      obtain ⟨y, hy, hry⟩ := prime_dvd_list_prod hr hdxs
      have hlt := hpx'.1 y hy
      have heq := (Nat.prime_dvd_prime_iff_eq hr (hprx y (by simp [hy]))).mp hry
      omega
    · have hcop_rx : Nat.Coprime (r * r) x :=
        ((Nat.coprime_primes hr hx).mpr hrx).mul_left ((Nat.coprime_primes hr hx).mpr hrx)
      exact not_prime_sq_dvd_pairwise_prod hr hpx'.2 (fun a ha => hprx a (by simp [ha]))
        (hcop_rx.dvd_of_dvd_mul_left hrr)

private lemma pairwise_lt_cons_of_lt_head {a b : ℕ} {xs : List ℕ}
    (hab : a < b) (hxs : (b :: xs).Pairwise (· < ·)) :
    (a :: b :: xs).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_, hxs⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hab
  · exact lt_trans hab ((List.pairwise_cons.mp hxs).1 x hx')

private lemma mul_filter_ne_prod {q : ℕ} :
    ∀ {xs : List ℕ}, xs.Nodup → q ∈ xs → q * (xs.filter (· ≠ q)).prod = xs.prod
  | [], _, hq => by simp at hq
  | x :: xs, hnd, hq => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.filter_cons, List.prod_cons]
    by_cases hxq : x = q
    · subst hxq
      have hfil : xs.filter (· ≠ x) = xs :=
        List.filter_eq_self.mpr fun y hy => decide_eq_true (fun h => hnd'.1 (h ▸ hy))
      rw [if_neg (by simp), hfil]
    · have hq' : q ∈ xs := (List.mem_cons.mp hq).resolve_left (Ne.symm hxq)
      have ih := mul_filter_ne_prod hnd'.2 hq'
      simp only [hxq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.prod_cons]
      rw [← mul_assoc, mul_comm q x, mul_assoc, ih]

private lemma prime_ge_11_of_ne {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) : 11 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first
    | exact absurd rfl h2
    | exact absurd rfl h3
    | exact absurd rfl h5
    | exact absurd rfl h7
    | exact absurd hp (by decide)

end OMA.Erdos470Card10ThreeEleven

open Finset ArithmeticFunction OMA.Erdos470Card10ThreeEleven in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1.H4 := by
  intro n hn ho ha hpd h3 hcard h9 h5 h7 h11
  have hn0 : n ≠ 0 := ha.pos.ne'
  have p3 : Nat.Prime 3 := by decide
  obtain ⟨m3, rfl⟩ := h3
  have hm30 : m3 ≠ 0 := fun h => hn0 (by simp [h])
  have hcop3 : Nat.Coprime 3 m3 :=
    p3.coprime_iff_not_dvd.mpr fun h => h9 (by obtain ⟨k, rfl⟩ := h; exact ⟨k, by ring⟩)
  have hsig_3m : sigma 1 (3 * m3) = 4 * sigma 1 m3 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop3, sigma_one_prime p3]
  have hab_n : 2 * (3 * m3) < sigma 1 (3 * m3) := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  have hE4 : (sigma 1 (3 * m3) - 2 * (3 * m3)) % 4 = 2 := by
    obtain ⟨k, hk⟩ := ho
    rw [hsig_3m]
    omega
  -- Prime factors of m3
  have hpf_m3 : m3.primeFactors = (3 * m3).primeFactors.erase 3 := by
    have h1 : (3 * m3).primeFactors = (3 : ℕ).primeFactors ∪ m3.primeFactors :=
      Nat.primeFactors_mul (by decide) hm30
    have h3m : 3 ∉ m3.primeFactors := fun hm =>
      p3.not_dvd_one (hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hm))
    rw [h1, p3.primeFactors, Finset.singleton_union, Finset.erase_insert h3m]
  have hcard_m3 : m3.primeFactors.card = 9 := by
    rw [hpf_m3, Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨p3, dvd_mul_right 3 m3, hn0⟩), hcard]
  have hall11 : ∀ p ∈ m3.primeFactors, 11 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hdn : p ∣ 3 * m3 := dvd_mul_of_dvd_right hdvd 3
    have hnot2 : p ≠ 2 := by
      rintro rfl; exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hdn)
    have hnot3 : p ≠ 3 := by
      rintro rfl; exact p3.not_dvd_one (hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hnot5 : p ≠ 5 := by rintro rfl; exact h5 hdn
    have hnot7 : p ≠ 7 := by rintro rfl; exact h7 hdn
    exact prime_ge_11_of_ne hpp hnot2 hnot3 hnot5 hnot7
  have h11_m3 : 11 ∣ m3 :=
    (show Nat.Coprime 11 3 by decide).dvd_of_dvd_mul_left h11
  let L : List ℕ := m3.primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_len : L.length = 9 := by rw [Finset.length_sort, hcard_m3]
  have hL_pair : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort m3.primeFactors (· ≤ ·)).and hL_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ m3.primeFactors := fun p => Finset.mem_sort _
  have hL_toFinset : L.toFinset = m3.primeFactors := by ext p; simp [hL_mem]
  have hL_prod : prodPow L m3.factorization = m3 := by
    rw [prodPow, ← List.prod_toFinset _ hL_nodup, hL_toFinset]
    have h1 := Nat.prod_factorization_pow_eq_self hm30
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1
  have hL_sig : prodSig L m3.factorization = sigma 1 m3 := by
    rw [prodSig, ← List.prod_toFinset _ hL_nodup, hL_toFinset]
    have h1 : sigma 1 m3 = m3.factorization.prod fun p k => sigma 1 (p ^ k) :=
      isMultiplicative_sigma.multiplicative_factorization _ hm30
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1.symm
  have hL_head11 : L.head? = some 11 := by
    cases hL : L with
    | nil => simp [hL] at hL_len
    | cons x xs =>
      have hx11 : 11 ≤ x := hall11 x ((hL_mem x).mp (by simp [hL]))
      have h11in : 11 ∈ x :: xs := hL ▸ (hL_mem 11).mpr
        (Nat.mem_primeFactors.mpr ⟨by decide, h11_m3, hm30⟩)
      rcases List.mem_cons.mp h11in with rfl | hmem
      · rfl
      · exfalso
        have hlt : x < 11 := (List.pairwise_cons.mp (hL ▸ hL_pair)).1 11 hmem
        omega
  have hL_pr : ∀ p ∈ L, p.Prime ∧ Nat.Coprime 3 p := fun p hp => by
    have hp' := (hL_mem p).mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hge := hall11 p hp'
    exact ⟨hpp, (Nat.coprime_primes p3 hpp).mpr (by omega)⟩
  have hL_a : ∀ p ∈ L, 1 ≤ m3.factorization p := fun p hp => by
    have hp' := (hL_mem p).mp hp
    exact (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hm30
      (Nat.dvd_of_mem_primeFactors hp')
  -- Split on E ≤ 38 vs 39 ≤ E
  by_cases hE38 : sigma 1 (3 * m3) - 2 * (3 * m3) ≤ 38
  · -- Case 1: Small excess
    have hsig3 : sigma 1 3 = 4 := by rw [sigma_one_prime p3]
    have hck := verifySmall_ok
    rw [← hsig3] at hck
    have hres := verifySmall_sound 40 9 0 3 L m3.factorization lowInit hck hL_len (by decide)
      (by decide) hL_pair hL_pr hL_a
      (fun p hp => by rw [hL_head11] at hp; simp at hp; subst hp; decide)
      (fun _ => hL_head11) (by decide) lowInit_valid
      (by rw [hL_prod]; exact hn)
      (by rw [hL_prod]; exact ha)
      (by rw [hL_prod]; exact hpd)
      (by rw [hL_prod]; exact hE38)
      (by rw [hL_prod]; exact hE4)
    rwa [hL_prod] at hres
  · -- Case 2: Large excess (39 ≤ E)
    have hE39 : 39 ≤ sigma 1 (3 * m3) - 2 * (3 * m3) := by omega
    have h3m_lt_2s : 3 * prodPow L m3.factorization < 2 * prodSig L m3.factorization := by
      rw [hL_prod, hL_sig]
      rw [hsig_3m] at hab_n
      omega
    have hpref5 : L.take 5 ∈ valid5List := by
      have h := checkPrefix5_sound 30 0 0 1 1 [] L m3.factorization checkPrefix5_ok (by decide)
        hL_len hL_pair (fun p hp => (hL_pr p hp).1) hL_a
        (fun p hp => by rw [hL_head11] at hp; simp at hp; subst hp; decide)
        (fun _ => hL_head11) (by decide) (by decide)
        (by simpa using h3m_lt_2s)
      simpa using h
    have hp8_lt : L[7]'(by omega) < 700 :=
      p8_lt_700 L m3.factorization hL_len hL_pair (fun p hp => (hL_pr p hp).1)
        (fun p hp => by rw [hL_head11] at hp; simp at hp; subst hp; omega) h3m_lt_2s
    -- Unpack L = [p1, p2, p3, p4, p5, p6, p7, p8, p9]
    rcases hLeq : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3', _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [hLeq] at hL_len)
    have hget_L := list_get_ge_primeAt L 0 hL_pair (fun p hp => (hL_pr p hp).1) (by omega)
      (fun p hp => by rw [hL_head11] at hp; simp at hp; subst hp; decide)
    have hp9_ge41 : 41 ≤ p9 := by
      have h := hget_L 8 (by omega)
      simp only [hLeq, zero_add, primeAt, List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    have hp8_lt' : p8 < 700 := by
      simpa [hLeq] using hp8_lt
    have hv5 : [p1, p2, p3', p4, p5] ∈ valid5List := by
      simpa [hLeq] using hpref5
    have hL_pair' : [p1, p2, p3', p4, p5, p6, p7, p8, p9].Pairwise (· < ·) := hLeq ▸ hL_pair
    have hp_mem : ∀ q ∈ [p1, p2, p3', p4, p5, p6, p7, p8, p9],
        q.Prime ∧ Nat.Coprime 3 q ∧ 1 ≤ m3.factorization q := fun q hq => by
      have hqL : q ∈ L := hLeq ▸ hq
      exact ⟨(hL_pr q hqL).1, (hL_pr q hqL).2, hL_a q hqL⟩
    have hlt_all : p1 < p2 ∧ p2 < p3' ∧ p3' < p4 ∧ p4 < p5 ∧
        p5 < p6 ∧ p6 < p7 ∧ p7 < p8 ∧ p8 < p9 := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hL_pair'
      exact ⟨hL_pair'.1.1, hL_pair'.2.1.1, hL_pair'.2.2.1.1, hL_pair'.2.2.2.1.1,
        hL_pair'.2.2.2.2.1.1, hL_pair'.2.2.2.2.2.1.1, hL_pair'.2.2.2.2.2.2.1.1,
        hL_pair'.2.2.2.2.2.2.2.1⟩
    -- Base b0 = 3 * p1 * p2 * p3' * p4 * p5
    let v5 : List ℕ := [p1, p2, p3', p4, p5]
    let b0list : List ℕ := 3 :: v5
    have hp1_11 : 11 ≤ p1 := by
      have := hget_L 0 (by omega); simpa [hLeq, primeAt] using this
    have hv5_pair : v5.Pairwise (· < ·) := by
      have htake5 : L.take 5 = v5 := by simp [hLeq, v5]
      rw [← htake5]
      exact hL_pair.take
    have hb0_nd : b0list.Nodup :=
      (pairwise_lt_cons_of_lt_head (by clear * - hp1_11; omega) hv5_pair).imp Nat.ne_of_lt
    have hb0_pr : ∀ q ∈ b0list, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact p3
      · exact (hp_mem q (List.mem_append_left [p6, p7, p8, p9] hq')).1
    have hb0_ck : checkBase b0list = true := by
      have hall := List.all_eq_true.mp bases_ok
      exact hall b0list (List.mem_map.mpr ⟨v5, hv5, rfl⟩)
    obtain ⟨hb0_cov, hb0_big, hb0_rat⟩ := checkBase_sound b0list hb0_nd hb0_pr hb0_ck
    set b0 := b0list.prod
    have hcop_b0 (q : ℕ) (hq : q.Prime) (hgt : p5 < q) : b0.Coprime q := by
      have hb0_eq : b0 = 3 * (p1 * (p2 * (p3' * (p4 * p5)))) := by
        dsimp only [b0, b0list, v5]; simp
      rw [hb0_eq]
      have hcp (r : ℕ) (hr : r.Prime) (hlt : r < q) : r.Coprime q :=
        (Nat.coprime_primes hr hq).mpr (Nat.ne_of_lt hlt)
      exact (hcp 3 p3 (by clear * - hp1_11 hlt_all hgt; omega)).mul_left <|
        (hcp p1 (hp_mem p1 (by simp)).1 (by clear * - hlt_all hgt; omega)).mul_left <|
        (hcp p2 (hp_mem p2 (by simp)).1 (by clear * - hlt_all hgt; omega)).mul_left <|
        (hcp p3' (hp_mem p3' (by simp)).1 (by clear * - hlt_all hgt; omega)).mul_left <|
        (hcp p4 (hp_mem p4 (by simp)).1 (by clear * - hlt_all hgt; omega)).mul_left
        (hcp p5 (hp_mem p5 (by simp)).1 hgt)
    -- Lift b0 -> b0 * p6 -> b0 * p6 * p7 -> b0 * p6 * p7 * p8 = m0
    have hp6_pr := (hp_mem p6 (by simp)).1
    have hp7_pr := (hp_mem p7 (by simp)).1
    have hp8_pr := (hp_mem p8 (by simp)).1
    have hp9_pr := (hp_mem p9 (by simp)).1
    obtain ⟨hc6, hb6, hr6⟩ := lift_coprime hp6_pr (hcop_b0 p6 hp6_pr hlt_all.2.2.2.2.1)
      (by clear * - hlt_all hp8_lt'; omega) hb0_cov hb0_big hb0_rat
    have hcop67 : (b0 * p6).Coprime p7 :=
      (hcop_b0 p7 hp7_pr (by clear * - hlt_all; omega)).mul_left
        ((Nat.coprime_primes hp6_pr hp7_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.1))
    obtain ⟨hc7, hb7, hr7⟩ := lift_coprime hp7_pr hcop67 (by clear * - hlt_all hp8_lt'; omega) hc6 hb6 hr6
    have hcop78 : (b0 * p6 * p7).Coprime p8 :=
      ((hcop_b0 p8 hp8_pr (by clear * - hlt_all; omega)).mul_left
        ((Nat.coprime_primes hp6_pr hp8_pr).mpr (Nat.ne_of_lt (by clear * - hlt_all; omega)))).mul_left
        ((Nat.coprime_primes hp7_pr hp8_pr).mpr (Nat.ne_of_lt hlt_all.2.2.2.2.2.2.1))
    obtain ⟨hc8, hb8, hr8⟩ := lift_coprime hp8_pr hcop78 (by clear * - hp8_lt'; omega) hc7 hb7 hr7
    set m0 := b0 * p6 * p7 * p8
    have hm0_eq : m0 = 3 * p1 * p2 * p3' * p4 * p5 * p6 * p7 * p8 := by
      dsimp only [m0, b0, b0list, v5]; simp only [List.prod_cons, List.prod_nil, mul_one]; ring
    have hm0_list : m0 = ([3, p1, p2, p3', p4, p5, p6, p7, p8] : List ℕ).prod := by
      rw [hm0_eq]; simp only [List.prod_cons, List.prod_nil, mul_one]; ring
    have hm0_pos : 0 < m0 := by
      rw [hm0_eq]
      have := (hp_mem p1 (by simp)).1.pos
      have := (hp_mem p2 (by simp)).1.pos
      have := (hp_mem p3' (by simp)).1.pos
      have := (hp_mem p4 (by simp)).1.pos
      have := (hp_mem p5 (by simp)).1.pos
      have := hp6_pr.pos; have := hp7_pr.pos; have := hp8_pr.pos
      positivity
    -- Subproduct coverage for every prime q | m0, q ≠ 3
    have hm0_sub_cov : ∀ q, q.Prime → q ∣ m0 → q ≠ 3 →
        11 ≤ q ∧ q ≤ 700 ∧ (m0 / q).Coprime q ∧ Covers (m0 / q).divisors 175 875 := by
      intro q hq hqm0 hq3
      have hq_in : q ∈ [p1, p2, p3', p4, p5, p6, p7, p8] := by
        obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq (hm0_list ▸ hqm0)
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq p3).mp hqr) hq3
        · have hr_pr : r.Prime := (hp_mem r (List.mem_append_left [p9] hr')).1
          rw [(Nat.prime_dvd_prime_iff_eq hq hr_pr).mp hqr]
          exact hr'
      have hq11 : 11 ≤ q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
        rcases hq_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (clear * - hp1_11 hlt_all; omega)
      have hqle : q ≤ 700 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
        rcases hq_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (clear * - hlt_all hp8_lt'; omega)
      have hcop_q : (m0 / q).Coprime q := by
        refine (hq.coprime_iff_not_dvd.mpr ?_).symm
        intro hq2
        have hqsq : q * q ∣ ([3, p1, p2, p3', p4, p5, p6, p7, p8] : List ℕ).prod := by
          rw [← hm0_list]
          obtain ⟨k, hk⟩ := hq2
          refine ⟨k, ?_⟩
          have hm0q := Nat.mul_div_cancel' hqm0
          rw [← hm0q, hk]; ring
        have hpx8 : ([p1, p2, p3', p4, p5, p6, p7, p8] : List ℕ).Pairwise (· < ·) := by
          have htake8 : L.take 8 = [p1, p2, p3', p4, p5, p6, p7, p8] := by simp [hLeq]
          rw [← htake8]
          exact hL_pair.take
        have hpx : ([3, p1, p2, p3', p4, p5, p6, p7, p8] : List ℕ).Pairwise (· < ·) :=
          pairwise_lt_cons_of_lt_head (by clear * - hp1_11; omega) hpx8
        have hprx : ∀ r ∈ [3, p1, p2, p3', p4, p5, p6, p7, p8], r.Prime := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact p3
          · exact (hp_mem r (List.mem_append_left [p9] hr')).1
        exact not_prime_sq_dvd_pairwise_prod hq hpx hprx hqsq
      have hm0q_ne0 : m0 / q ≠ 0 := by
        have h := Nat.mul_div_cancel' hqm0
        intro h0; rw [h0, mul_zero] at h; omega
      have hcov_q : Covers (m0 / q).divisors 175 875 := by
        by_cases hqv5 : q ∈ v5
        · -- q ∈ v5: subproduct w0 = (3 :: v5.filter (· ≠ q)).prod divides m0 / q
          let wlist := 3 :: v5.filter (· ≠ q)
          have hw_ck : checkSub wlist = true := by
            have hall := List.all_eq_true.mp subs_ok
            refine hall wlist (List.mem_flatMap.mpr ⟨v5, hv5, List.mem_map.mpr ⟨q, hqv5, rfl⟩⟩)
          have hw_pos : 0 < wlist.prod := by
            refine List.prod_pos fun r hr => ?_
            simp only [wlist, List.mem_cons, List.mem_filter] at hr
            rcases hr with rfl | ⟨hr5, _⟩
            · decide
            · exact (hb0_pr r (by simp [b0list, hr5])).pos
          have hw_cov := checkSub_sound wlist hw_ck hw_pos.ne'
          have hw_dvd : wlist.prod ∣ m0 / q := by
            have hq_mul : q * wlist.prod = b0 := by
              dsimp only [wlist, b0, b0list]
              rw [List.prod_cons, List.prod_cons, ← mul_assoc, mul_comm q 3, mul_assoc,
                  mul_filter_ne_prod (hv5_pair.imp Nat.ne_of_lt) hqv5]
            have h1 : q * wlist.prod ∣ q * (m0 / q) := by
              rw [hq_mul, Nat.mul_div_cancel' hqm0]
              exact ⟨p6 * p7 * p8, by dsimp only [m0]; ring⟩
            exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h1
          exact covers_mono (Nat.divisors_subset_of_dvd hm0q_ne0 hw_dvd) hw_cov
        · -- q ∈ {p6, p7, p8}: b0 divides m0 / q, and b0.properDivisors covers [39, 2619000 - 39] ⊇ [175, 875]
          have hb0_dvd : b0 ∣ m0 / q := by
            have hq678 : q = p6 ∨ q = p7 ∨ q = p8 := by
              have hq_app : q ∈ v5 ++ [p6, p7, p8] := hq_in
              have hq_r : q ∈ [p6, p7, p8] := (List.mem_append.mp hq_app).resolve_left hqv5
              simpa only [List.mem_cons, List.not_mem_nil, or_false] using hq_r
            have h1 : q * b0 ∣ q * (m0 / q) := by
              rw [Nat.mul_div_cancel' hqm0]
              rcases hq678 with rfl | rfl | rfl
              · exact ⟨p7 * p8, by dsimp only [m0]; ring⟩
              · exact ⟨p6 * p8, by dsimp only [m0]; ring⟩
              · exact ⟨p6 * p7, by dsimp only [m0]; ring⟩
            exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h1
          have hb0_cov' : Covers b0.divisors 175 875 :=
            covers_subinterval (by decide) (by clear * - hb0_big; omega)
              (covers_mono Nat.properDivisors_subset_divisors hb0_cov)
          exact covers_mono (Nat.divisors_subset_of_dvd hm0q_ne0 hb0_dvd) hb0_cov'
      exact ⟨hq11, hqle, hcop_q, hcov_q⟩
    -- Write 3 * m3 = m * p9 ^ e9 where m = m0 * t
    let e9 := m3.factorization p9
    let m := 3 * (p1 ^ m3.factorization p1 * p2 ^ m3.factorization p2 *
      p3' ^ m3.factorization p3' * p4 ^ m3.factorization p4 * p5 ^ m3.factorization p5 *
      p6 ^ m3.factorization p6 * p7 ^ m3.factorization p7 * p8 ^ m3.factorization p8)
    let t := p1 ^ (m3.factorization p1 - 1) * p2 ^ (m3.factorization p2 - 1) *
      p3' ^ (m3.factorization p3' - 1) * p4 ^ (m3.factorization p4 - 1) *
      p5 ^ (m3.factorization p5 - 1) * p6 ^ (m3.factorization p6 - 1) *
      p7 ^ (m3.factorization p7 - 1) * p8 ^ (m3.factorization p8 - 1)
    have hsplit_n : 3 * m3 = m * p9 ^ e9 := by
      have h1 := hL_prod
      rw [hLeq] at h1
      simp only [prodPow, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
      conv_lhs => rw [← h1]
      dsimp only [m, e9]
      ring
    have hm_eq_m0t : m = m0 * t := by
      have hpow (q : ℕ) (hq : q ∈ [p1, p2, p3', p4, p5, p6, p7, p8, p9]) :
          q * q ^ (m3.factorization q - 1) = q ^ m3.factorization q := by
        have h1 := (hp_mem q hq).2.2
        rw [← pow_succ', Nat.sub_add_cancel h1]
      dsimp only [m, t]
      rw [hm0_eq]
      calc 3 * (p1 ^ m3.factorization p1 * p2 ^ m3.factorization p2 *
            p3' ^ m3.factorization p3' * p4 ^ m3.factorization p4 *
            p5 ^ m3.factorization p5 * p6 ^ m3.factorization p6 *
            p7 ^ m3.factorization p7 * p8 ^ m3.factorization p8)
          = 3 * ((p1 * p1 ^ (m3.factorization p1 - 1)) * (p2 * p2 ^ (m3.factorization p2 - 1)) *
            (p3' * p3' ^ (m3.factorization p3' - 1)) * (p4 * p4 ^ (m3.factorization p4 - 1)) *
            (p5 * p5 ^ (m3.factorization p5 - 1)) * (p6 * p6 ^ (m3.factorization p6 - 1)) *
            (p7 * p7 ^ (m3.factorization p7 - 1)) * (p8 * p8 ^ (m3.factorization p8 - 1))) := by
            rw [hpow p1 (by simp), hpow p2 (by simp), hpow p3' (by simp), hpow p4 (by simp),
                hpow p5 (by simp), hpow p6 (by simp), hpow p7 (by simp), hpow p8 (by simp)]
        _ = 3 * p1 * p2 * p3' * p4 * p5 * p6 * p7 * p8 *
            (p1 ^ (m3.factorization p1 - 1) * p2 ^ (m3.factorization p2 - 1) *
            p3' ^ (m3.factorization p3' - 1) * p4 ^ (m3.factorization p4 - 1) *
            p5 ^ (m3.factorization p5 - 1) * p6 ^ (m3.factorization p6 - 1) *
            p7 ^ (m3.factorization p7 - 1) * p8 ^ (m3.factorization p8 - 1)) := by ring
    have ht_pos : 0 < t := by
      dsimp only [t]
      have := (hp_mem p1 (by simp)).1.pos; have := (hp_mem p2 (by simp)).1.pos
      have := (hp_mem p3' (by simp)).1.pos; have := (hp_mem p4 (by simp)).1.pos
      have := (hp_mem p5 (by simp)).1.pos; have := hp6_pr.pos
      have := hp7_pr.pos; have := hp8_pr.pos
      positivity
    have ht_pr : ∀ q, q.Prime → q ∣ t → q ∣ m0 ∧ q ≠ 3 := by
      intro q hq hqt
      have hdiv_pow (r k : ℕ) (hr : r.Prime) (h : q ∣ r ^ k) : q = r :=
        (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
      dsimp only [t] at hqt
      repeat' (rcases hq.dvd_mul.mp hqt with hqt | hqt)
      · have hqeq := hdiv_pow p1 _ (hp_mem p1 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hm0_eq]; exact ⟨3 * p2 * p3' * p4 * p5 * p6 * p7 * p8, by ring⟩,
          by clear * - hp1_11; omega⟩
      · have hqeq := hdiv_pow p2 _ (hp_mem p2 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hm0_eq]; exact ⟨3 * p1 * p3' * p4 * p5 * p6 * p7 * p8, by ring⟩,
          by clear * - hp1_11 hlt_all; omega⟩
      · have hqeq := hdiv_pow p3' _ (hp_mem p3' (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hm0_eq]; exact ⟨3 * p1 * p2 * p4 * p5 * p6 * p7 * p8, by ring⟩,
          by clear * - hp1_11 hlt_all; omega⟩
      · have hqeq := hdiv_pow p4 _ (hp_mem p4 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hm0_eq]; exact ⟨3 * p1 * p2 * p3' * p5 * p6 * p7 * p8, by ring⟩,
          by clear * - hp1_11 hlt_all; omega⟩
      · have hqeq := hdiv_pow p5 _ (hp_mem p5 (by simp)).1 hqt; rw [hqeq]
        exact ⟨by rw [hm0_eq]; exact ⟨3 * p1 * p2 * p3' * p4 * p6 * p7 * p8, by ring⟩,
          by clear * - hp1_11 hlt_all; omega⟩
      · have hqeq := hdiv_pow p6 _ hp6_pr hqt; rw [hqeq]
        exact ⟨by rw [hm0_eq]; exact ⟨3 * p1 * p2 * p3' * p4 * p5 * p7 * p8, by ring⟩,
          by clear * - hp1_11 hlt_all; omega⟩
      · have hqeq := hdiv_pow p7 _ hp7_pr hqt; rw [hqeq]
        exact ⟨by rw [hm0_eq]; exact ⟨3 * p1 * p2 * p3' * p4 * p5 * p6 * p8, by ring⟩,
          by clear * - hp1_11 hlt_all; omega⟩
      · have hqeq := hdiv_pow p8 _ hp8_pr hqt; rw [hqeq]
        exact ⟨by rw [hm0_eq]; exact ⟨3 * p1 * p2 * p3' * p4 * p5 * p6 * p7, by ring⟩,
          by clear * - hp1_11 hlt_all; omega⟩
    have hcov_m : Covers m.properDivisors 39 (sigma 1 m - m - 39) := by
      rw [hm_eq_m0t]
      exact (lift_extra_powers m0 hm0_sub_cov t ht_pos ht_pr hc8 hb8 hr8).1
    have hcop_m9 : m.Coprime p9 := by
      have hcp (r : ℕ) (hr : r.Prime) (hlt : r < p9) (k : ℕ) : (r ^ k).Coprime p9 :=
        ((Nat.coprime_primes hr hp9_pr).mpr (Nat.ne_of_lt hlt)).pow_left k
      dsimp only [m]
      exact ((Nat.coprime_primes p3 hp9_pr).mpr (by clear * - hp9_ge41; omega)).mul_left <|
        (((((((hcp p1 (hp_mem p1 (by simp)).1 (by clear * - hlt_all; omega) _).mul_left
          (hcp p2 (hp_mem p2 (by simp)).1 (by clear * - hlt_all; omega) _)).mul_left
          (hcp p3' (hp_mem p3' (by simp)).1 (by clear * - hlt_all; omega) _)).mul_left
          (hcp p4 (hp_mem p4 (by simp)).1 (by clear * - hlt_all; omega) _)).mul_left
          (hcp p5 (hp_mem p5 (by simp)).1 (by clear * - hlt_all; omega) _)).mul_left
          (hcp p6 hp6_pr (by clear * - hlt_all; omega) _)).mul_left
          (hcp p7 hp7_pr (by clear * - hlt_all; omega) _)).mul_left
          (hcp p8 hp8_pr hlt_all.2.2.2.2.2.2.2 _)
    have hm_ge : 10 ^ 11 ≤ m := by
      have h1 : m0 ≤ m := by rw [hm_eq_m0t]; exact Nat.le_mul_of_pos_right m0 ht_pos
      have hg0 : 11 ≤ p1 := hp1_11
      have hg1 : 13 ≤ p2 := by have := hget_L 1 (by simp [hLeq]); simpa [hLeq, primeAt] using this
      have hg2 : 17 ≤ p3' := by have := hget_L 2 (by simp [hLeq]); simpa [hLeq, primeAt] using this
      have hg3 : 19 ≤ p4 := by have := hget_L 3 (by simp [hLeq]); simpa [hLeq, primeAt] using this
      have hg4 : 23 ≤ p5 := by have := hget_L 4 (by simp [hLeq]); simpa [hLeq, primeAt] using this
      have hg5 : 29 ≤ p6 := by have := hget_L 5 (by simp [hLeq]); simpa [hLeq, primeAt] using this
      have hg6 : 31 ≤ p7 := by have := hget_L 6 (by simp [hLeq]); simpa [hLeq, primeAt] using this
      have hg7 : 37 ≤ p8 := by have := hget_L 7 (by simp [hLeq]); simpa [hLeq, primeAt] using this
      have hm0_lo : 3 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 ≤ m0 := by
        rw [hm0_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hg0) hg1) hg2)
            hg3) hg4) hg5) hg6) hg7
      have hnum : 10 ^ 11 ≤ 3 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 := by decide
      exact (hnum.trans hm0_lo).trans h1
    rw [hsplit_n] at hn ha hpd hE39 ⊢
    exact lift_last_prime hp9_pr hcop_m9 (hp_mem p9 (by simp)).2.2 hp9_ge41 hm_ge hn ha hpd
      hcov_m hE39
