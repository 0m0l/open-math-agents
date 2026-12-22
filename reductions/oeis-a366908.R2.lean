import OMAStatements.S_oeis_a366908
import Mathlib

-- Reduction oeis-a366908.R2 of A366908: Lexicographically earliest infinite sequence of distinct positive integers such that, for n > 1, a(n) shares a factor with n but d
-- Credit: @rongou
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The permutation conjecture is reduced to two statements about the primes only: every prime
-- q > 11 enters the sequence exactly at index 2q. H1 says the term just before index 2q is not a
-- multiple of q, H2 says no positive even number below q is still unused at index 2q. Together they
-- give a(2q) = q. Everything else is proved here: every step of the greedy rule is well defined,
-- the terms are positive and distinct, and every positive integer x occurs. For x with an odd prime
-- factor p, Dirichlet's theorem gives a large prime q with p dividing 2q + 1 and q + 1 divisible by a
-- prime not dividing x; then a(2q) = q is coprime to x, so x is admissible at index 2q + 1 and
-- greediness forces it to be used. For x a power of 2 the index 2^t works, because the look-ahead
-- rule makes a(2^t - 1) odd.
-- Numerically a(2q) = q holds for all primes 11 < q < 100000 (it fails only for q = 3 and q = 11),
-- and for n >= 33 up to 200000 every number below n/2 has been used before index n.

namespace OMA.R_oeis_a366908_R2

/-- For every prime `q > 11`, the term at index `2q - 1` is not a multiple of `q`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 11 < q → ¬ q ∣ OMA.S_oeis_a366908.a (2 * q - 1)

/-- For every prime `q > 11`, every positive even number below `q` occurs before index `2q`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 11 < q → ∀ m : ℕ, 0 < m → m < q → Even m →
    ∃ i : ℕ, 1 ≤ i ∧ i < 2 * q ∧ OMA.S_oeis_a366908.a i = m

lemma a_one : S_oeis_a366908.a 1 = 1 := rfl

lemma a_succ_succ (k : ℕ) :
    S_oeis_a366908.a (k + 2) = S_oeis_a366908.next (k + 2) (S_oeis_a366908.terms k) := rfl

lemma mem_terms (k m : ℕ) :
    m ∈ S_oeis_a366908.terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ S_oeis_a366908.a i = m := by
  induction k with
  | zero =>
    constructor
    · intro h
      have hm : m = 1 := by simpa [S_oeis_a366908.terms] using h
      exact ⟨1, le_refl 1, le_refl 1, by rw [hm]; rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      have hi : i = 1 := by omega
      subst hi
      simp [S_oeis_a366908.terms, S_oeis_a366908.a]
  | succ k ih =>
    have hT : S_oeis_a366908.terms (k + 1) =
        S_oeis_a366908.next (k + 2) (S_oeis_a366908.terms k) :: S_oeis_a366908.terms k := rfl
    rw [hT, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨k + 2, by omega, by omega, by rw [a_succ_succ]; exact h.symm⟩
      · exact ⟨i, h1, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.lt_or_ge i (k + 2) with h | h
      · exact Or.inr ⟨i, h1, by omega, h3⟩
      · have hi : i = k + 2 := by omega
        subst hi
        left
        rw [← h3, a_succ_succ]

lemma step_spec_of (k : ℕ)
    (hr : ∃ r : ℕ, r.Prime ∧ r ∣ k + 2 ∧ ¬ r ∣ S_oeis_a366908.a (k + 1)) :
    0 < S_oeis_a366908.a (k + 2) ∧ S_oeis_a366908.a (k + 2) ∉ S_oeis_a366908.terms k ∧
      S_oeis_a366908.a (k + 2) ≠ k + 2 ∧ 1 < Nat.gcd (S_oeis_a366908.a (k + 2)) (k + 2) ∧
      Nat.gcd (S_oeis_a366908.a (k + 2)) (S_oeis_a366908.a (k + 1)) = 1 ∧
      ¬ (k + 3).primeFactors ⊆ (S_oeis_a366908.a (k + 2)).primeFactors := by
  obtain ⟨r, hrp, hrd, hra⟩ := hr
  have hne : {m : ℕ | 0 < m ∧ m ∉ S_oeis_a366908.terms k ∧ m ≠ k + 2 ∧
      1 < Nat.gcd m (k + 2) ∧ Nat.gcd m ((S_oeis_a366908.terms k).headD 0) = 1 ∧
      ¬ (k + 2 + 1).primeFactors ⊆ m.primeFactors}.Nonempty := by
    have hmem : ∀ y ∈ S_oeis_a366908.terms k,
        y ≤ (S_oeis_a366908.terms k).toFinset.sup id := by
      intro y hy
      exact Finset.le_sup (f := id) (List.mem_toFinset.mpr hy)
    have hlt : (S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1 <
        r ^ ((S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1) :=
      Nat.lt_pow_self hrp.one_lt
    refine ⟨r ^ ((S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1),
      pow_pos hrp.pos _, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := hmem _ h
      omega
    · omega
    · have hd : r ∣ Nat.gcd (r ^ ((S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1))
          (k + 2) := Nat.dvd_gcd (dvd_pow_self r (Nat.succ_ne_zero _)) hrd
      have hpos : 0 < Nat.gcd (r ^ ((S_oeis_a366908.terms k).toFinset.sup id + (k + 2) + 1))
          (k + 2) := Nat.gcd_pos_of_pos_right _ (by omega)
      have h1 := Nat.le_of_dvd hpos hd
      have h2 := hrp.two_le
      omega
    · have hc : Nat.Coprime r (S_oeis_a366908.a (k + 1)) :=
        (Nat.Prime.coprime_iff_not_dvd hrp).mpr hra
      exact Nat.Coprime.pow_left _ hc
    · intro hsub
      have hs : (k + 2 + 1).minFac ∈ (k + 2 + 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
      have hin := hsub hs
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hrp, Finset.mem_singleton] at hin
      have h1 : r ∣ k + 2 + 1 := hin ▸ Nat.minFac_dvd _
      have h2 : r ∣ 1 := (Nat.dvd_add_right hrd).mp h1
      exact hrp.one_lt.ne' (Nat.dvd_one.mp h2)
  exact Nat.sInf_mem hne

lemma step_spec (k : ℕ) :
    0 < S_oeis_a366908.a (k + 2) ∧ S_oeis_a366908.a (k + 2) ∉ S_oeis_a366908.terms k ∧
      S_oeis_a366908.a (k + 2) ≠ k + 2 ∧ 1 < Nat.gcd (S_oeis_a366908.a (k + 2)) (k + 2) ∧
      Nat.gcd (S_oeis_a366908.a (k + 2)) (S_oeis_a366908.a (k + 1)) = 1 ∧
      ¬ (k + 3).primeFactors ⊆ (S_oeis_a366908.a (k + 2)).primeFactors := by
  induction k with
  | zero =>
    exact step_spec_of 0 ⟨2, Nat.prime_two, by norm_num, by rw [a_one]; norm_num⟩
  | succ j ih =>
    apply step_spec_of
    obtain ⟨hpos, -, -, -, -, hsub⟩ := ih
    rw [Finset.not_subset] at hsub
    obtain ⟨r, hr1, hr2⟩ := hsub
    have hr := Nat.mem_primeFactors.mp hr1
    refine ⟨r, hr.1, hr.2.1, ?_⟩
    intro hd
    exact hr2 (Nat.mem_primeFactors.mpr ⟨hr.1, hd, hpos.ne'⟩)

lemma step_le (k m : ℕ) (h1 : 0 < m) (h2 : m ∉ S_oeis_a366908.terms k)
    (h3 : m ≠ k + 2) (h4 : 1 < Nat.gcd m (k + 2))
    (h5 : Nat.gcd m (S_oeis_a366908.a (k + 1)) = 1)
    (h6 : ¬ (k + 3).primeFactors ⊆ m.primeFactors) : S_oeis_a366908.a (k + 2) ≤ m := by
  have hm : m ∈ {m : ℕ | 0 < m ∧ m ∉ S_oeis_a366908.terms k ∧ m ≠ k + 2 ∧
      1 < Nat.gcd m (k + 2) ∧ Nat.gcd m ((S_oeis_a366908.terms k).headD 0) = 1 ∧
      ¬ (k + 2 + 1).primeFactors ⊆ m.primeFactors} := ⟨h1, h2, h3, h4, h5, h6⟩
  exact Nat.sInf_le hm

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < S_oeis_a366908.a n := by
  rcases n with _ | _ | k
  · omega
  · show 0 < S_oeis_a366908.a 1
    rw [a_one]
    exact Nat.one_pos
  · exact (step_spec k).1

lemma a_ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    S_oeis_a366908.a i ≠ S_oeis_a366908.a j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  intro h
  exact (step_spec k).2.1 ((mem_terms k _).mpr ⟨i, hi, by omega, h⟩)

lemma a_two_q (h1 : H1) (h2 : H2) (q : ℕ) (hq : q.Prime) (h11 : 11 < q) :
    S_oeis_a366908.a (2 * q) = q := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * q = k + 2 := ⟨2 * q - 2, by omega⟩
  have hk1 : k + 1 = 2 * q - 1 := by omega
  have hle : S_oeis_a366908.a (k + 2) ≤ q := by
    apply step_le k q hq.pos
    · intro hmem
      obtain ⟨i, hi1, hi2, hi3⟩ := (mem_terms k q).mp hmem
      rcases i with _ | _ | j
      · omega
      · have h0 : S_oeis_a366908.a 1 = q := hi3
        rw [a_one] at h0
        omega
      · have hs := step_spec j
        have hi3' : S_oeis_a366908.a (j + 2) = q := hi3
        rw [hi3'] at hs
        have hdvd : q ∣ j + 2 := by
          by_contra hnd
          have hc : Nat.gcd q (j + 2) = 1 := (Nat.Prime.coprime_iff_not_dvd hq).mpr hnd
          have h4 := hs.2.2.2.1
          omega
        obtain ⟨c, hc⟩ := hdvd
        have hc1 : c = 1 := by
          rcases c with _ | _ | c
          · omega
          · rfl
          · exfalso
            have : q * 2 ≤ q * (c + 1 + 1) := Nat.mul_le_mul_left q (by omega)
            omega
        subst hc1
        exact hs.2.2.1 (by omega)
    · omega
    · have hg : Nat.gcd q (k + 2) = q := by
        rw [← hk]
        exact Nat.gcd_eq_left (dvd_mul_left q 2)
      rw [hg]
      exact hq.one_lt
    · rw [hk1]
      exact (Nat.Prime.coprime_iff_not_dvd hq).mpr (h1 q hq h11)
    · intro hsub
      have hk3 : k + 3 = 2 * q + 1 := by omega
      have hs : (k + 3).minFac ∈ (k + 3).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
      have hin := hsub hs
      rw [hq.primeFactors, Finset.mem_singleton] at hin
      have hd : q ∣ k + 3 := hin ▸ Nat.minFac_dvd _
      rw [hk3] at hd
      have hd1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_left q 2)).mp hd
      exact hq.one_lt.ne' (Nat.dvd_one.mp hd1)
  rw [hk]
  rcases Nat.lt_or_ge (S_oeis_a366908.a (k + 2)) q with hlt | hge
  · exfalso
    have hs := step_spec k
    have hev : Even (S_oeis_a366908.a (k + 2)) := by
      by_contra hodd
      have hc2 : Nat.Coprime (S_oeis_a366908.a (k + 2)) 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (fun h => hodd (even_iff_two_dvd.mpr h))).symm
      have hcq : Nat.Coprime (S_oeis_a366908.a (k + 2)) q :=
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr (Nat.not_dvd_of_pos_of_lt hs.1 hlt)).symm
      have hc : Nat.Coprime (S_oeis_a366908.a (k + 2)) (2 * q) := Nat.Coprime.mul_right hc2 hcq
      rw [hk] at hc
      have hc' : Nat.gcd (S_oeis_a366908.a (k + 2)) (k + 2) = 1 := hc
      have h4 := hs.2.2.2.1
      omega
    obtain ⟨i, hi1, hi2, hi3⟩ := h2 q hq h11 _ hs.1 hlt hev
    exact a_ne i (k + 2) hi1 (by omega) hi3
  · omega

lemma exists_bound (x : ℕ)
    (h : ∀ y, 1 ≤ y → y < x → ∃ n, 1 ≤ n ∧ S_oeis_a366908.a n = y) :
    ∃ B, ∀ y, 1 ≤ y → y < x → ∃ n, 1 ≤ n ∧ n ≤ B ∧ S_oeis_a366908.a n = y := by
  induction x with
  | zero => exact ⟨0, fun y _ hy => absurd hy (Nat.not_lt_zero y)⟩
  | succ x ih =>
    obtain ⟨B, hB⟩ := ih (fun y h1 h2 => h y h1 (Nat.lt_succ_of_lt h2))
    rcases Nat.eq_zero_or_pos x with hx | hx
    · exact ⟨B, fun y h1 h2 => by omega⟩
    · obtain ⟨n, hn1, hn2⟩ := h x hx (Nat.lt_succ_self x)
      refine ⟨max B n, fun y h1 h2 => ?_⟩
      rcases Nat.lt_or_ge y x with hy | hy
      · obtain ⟨m, hm1, hm2, hm3⟩ := hB y h1 hy
        exact ⟨m, hm1, le_trans hm2 (le_max_left _ _), hm3⟩
      · have hyx : y = x := by omega
        subst hyx
        exact ⟨n, hn1, le_max_right _ _, hn2⟩

lemma absurd_of_valid (x B k : ℕ)
    (hB : ∀ y, 1 ≤ y → y < x → ∃ n, 1 ≤ n ∧ n ≤ B ∧ S_oeis_a366908.a n = y)
    (hx : ∀ n, 1 ≤ n → S_oeis_a366908.a n ≠ x) (hk : B < k + 2)
    (h1 : 0 < x) (h3 : x ≠ k + 2) (h4 : 1 < Nat.gcd x (k + 2))
    (h5 : Nat.gcd x (S_oeis_a366908.a (k + 1)) = 1)
    (h6 : ¬ (k + 3).primeFactors ⊆ x.primeFactors) : False := by
  have hnot : x ∉ S_oeis_a366908.terms k := by
    intro hm
    obtain ⟨i, hi1, -, hi3⟩ := (mem_terms k x).mp hm
    exact hx i hi1 hi3
  have hle := step_le k x h1 hnot h3 h4 h5 h6
  have hne := hx (k + 2) (by omega)
  have hpos := (step_spec k).1
  obtain ⟨n, hn1, hn2, hn3⟩ := hB (S_oeis_a366908.a (k + 2)) hpos (lt_of_le_of_ne hle hne)
  exact a_ne n (k + 2) hn1 (by omega) hn3

lemma surj (h1 : H1) (h2 : H2) :
    ∀ x, 1 ≤ x → ∃ n, 1 ≤ n ∧ S_oeis_a366908.a n = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx1
    by_contra hcon
    have hx : ∀ n, 1 ≤ n → S_oeis_a366908.a n ≠ x := fun n hn h => hcon ⟨n, hn, h⟩
    obtain ⟨B, hB⟩ := exists_bound x (fun y hy1 hy2 => ih y hy2 hy1)
    have hx2 : 2 ≤ x := by
      rcases Nat.lt_or_ge x 2 with h | h
      · have hx1' : x = 1 := by omega
        subst hx1'
        exact absurd a_one (hx 1 le_rfl)
      · exact h
    by_cases hodd : ∃ p, p.Prime ∧ p ∣ x ∧ p ≠ 2
    · obtain ⟨p, hp, hpx, hp2⟩ := hodd
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have hple : p ≤ x := Nat.le_of_dvd (by omega) hpx
      obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes (x + 3)
      have hpr : Nat.Coprime p r := by
        rw [Nat.coprime_primes hp hr]
        omega
      have hcp : (Nat.chineseRemainder hpr ((p - 1) / 2) (r - 1) : ℕ) ≡ (p - 1) / 2 [MOD p] :=
        (Nat.chineseRemainder hpr ((p - 1) / 2) (r - 1)).2.1
      have hcr : (Nat.chineseRemainder hpr ((p - 1) / 2) (r - 1) : ℕ) ≡ r - 1 [MOD r] :=
        (Nat.chineseRemainder hpr ((p - 1) / 2) (r - 1)).2.2
      have hc1 : Nat.Coprime (Nat.chineseRemainder hpr ((p - 1) / 2) (r - 1) : ℕ) p := by
        have h := hcp.gcd_eq
        rw [Nat.Coprime, h]
        have hnd : ¬ p ∣ (p - 1) / 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
      have hc2 : Nat.Coprime (Nat.chineseRemainder hpr ((p - 1) / 2) (r - 1) : ℕ) r := by
        have h := hcr.gcd_eq
        rw [Nat.Coprime, h]
        have hnd : ¬ r ∣ r - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact ((Nat.Prime.coprime_iff_not_dvd hr).mpr hnd).symm
      obtain ⟨q, hqgt, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_modEq (B + x + 11)
        (Nat.mul_ne_zero hp.ne_zero hr.ne_zero) (Nat.Coprime.mul_right hc1 hc2)
      have hq11 : 11 < q := by omega
      have hqp : q ≡ (p - 1) / 2 [MOD p] := (Nat.ModEq.of_mul_right r hqc).trans hcp
      have hqr : q ≡ r - 1 [MOD r] := (Nat.ModEq.of_mul_left p hqc).trans hcr
      have hpN : p ∣ 2 * q + 1 := by
        have h : 2 * q + 1 ≡ 2 * ((p - 1) / 2) + 1 [MOD p] := (hqp.mul_left 2).add_right 1
        have h' : 2 * ((p - 1) / 2) + 1 = p := by omega
        rw [h'] at h
        exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      have hrN : r ∣ q + 1 := by
        have h : q + 1 ≡ r - 1 + 1 [MOD r] := hqr.add_right 1
        have h' : r - 1 + 1 = r := by
          have := hr.two_le
          omega
        rw [h'] at h
        exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      have ha : S_oeis_a366908.a (2 * q) = q := a_two_q h1 h2 q hq hq11
      obtain ⟨k, hk⟩ : ∃ k, 2 * q + 1 = k + 2 := ⟨2 * q - 1, by omega⟩
      have hk1 : k + 1 = 2 * q := by omega
      apply absurd_of_valid x B k hB hx (by omega) (by omega) (by omega)
      · rw [← hk]
        have hd : p ∣ Nat.gcd x (2 * q + 1) := Nat.dvd_gcd hpx hpN
        have hpos : 0 < Nat.gcd x (2 * q + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
        have hle := Nat.le_of_dvd hpos hd
        omega
      · rw [hk1, ha]
        have hnd : ¬ q ∣ x := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd).symm
      · intro hsub
        have hk3 : k + 3 = 2 * (q + 1) := by omega
        have hmem : r ∈ (k + 3).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr, by rw [hk3]; exact Dvd.dvd.mul_left hrN 2, by omega⟩
        have hrx := (Nat.mem_primeFactors.mp (hsub hmem)).2.1
        have hle := Nat.le_of_dvd (by omega) hrx
        omega
    · have hall : ∀ s, s.Prime → s ∣ x → s = 2 := by
        intro s hs hsx
        by_contra h
        exact hodd ⟨s, hs, hsx, h⟩
      have h2x : 2 ∣ x := by
        have h := hall _ (Nat.minFac_prime (by omega : x ≠ 1)) (Nat.minFac_dvd x)
        rw [← h]
        exact Nat.minFac_dvd x
      have hpow : B + x + 2 < 2 ^ (B + x + 2) := Nat.lt_pow_self (by norm_num)
      obtain ⟨j, hj⟩ : ∃ j, 2 ^ (B + x + 2) = j + 3 := ⟨2 ^ (B + x + 2) - 3, by omega⟩
      have hspec := step_spec j
      have h2a : ¬ 2 ∣ S_oeis_a366908.a (j + 2) := by
        intro hd
        apply hspec.2.2.2.2.2
        rw [← hj, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
        intro s hs
        rw [Finset.mem_singleton] at hs
        subst hs
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hspec.1.ne'⟩
      have hN : j + 1 + 2 = 2 ^ (B + x + 2) := by omega
      apply absurd_of_valid x B (j + 1) hB hx (by omega) (by omega) (by omega)
      · have h2N : 2 ∣ j + 1 + 2 := by
          rw [hN]
          exact dvd_pow_self 2 (by omega)
        have hd : 2 ∣ Nat.gcd x (j + 1 + 2) := Nat.dvd_gcd h2x h2N
        have hpos : 0 < Nat.gcd x (j + 1 + 2) := Nat.gcd_pos_of_pos_left _ (by omega)
        have hle := Nat.le_of_dvd hpos hd
        omega
      · by_contra hg
        obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd hg
        have hsx : s ∣ x := hsd.trans (Nat.gcd_dvd_left _ _)
        have hsa : s ∣ S_oeis_a366908.a (j + 1 + 1) := hsd.trans (Nat.gcd_dvd_right _ _)
        rw [hall s hs hsx] at hsa
        exact h2a hsa
      · intro hsub
        have hN3 : j + 1 + 3 = 2 ^ (B + x + 2) + 1 := by omega
        have hs : (j + 1 + 3).minFac ∈ (j + 1 + 3).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
        have hsx := (Nat.mem_primeFactors.mp (hsub hs)).2.1
        have h2' := hall _ (Nat.minFac_prime (by omega)) hsx
        have hd : 2 ∣ j + 1 + 3 := h2' ▸ Nat.minFac_dvd _
        rw [hN3] at hd
        have hd1 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp hd
        omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366908.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact a_pos n hn
  · intro i hi j hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact a_ne i j hi h hij
    · exact a_ne j i hj h hij.symm
  · intro x hx
    obtain ⟨n, hn, hnx⟩ := surj h1 h2 x hx
    exact ⟨n, hn, hnx⟩

end OMA.R_oeis_a366908_R2
