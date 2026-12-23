import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H2.R1.H4`

Proves the elementary Chebyshev bound, prime-power difference bound for `n ≡ 5 (mod 8)`,
Gaussian-Mellin inverse transform and tail bound, and the Cauchy pole integral formula on
a rectangle.
-/


open scoped Real ComplexConjugate
open MeasureTheory Complex

namespace B5Step4A

-- ## 1. Elementary Chebyshev upper bound `psi N ≤ (2 * log 2) * N`

noncomputable def psi (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

noncomputable def psi5 (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5), ArithmeticFunction.vonMangoldt n

noncomputable def theta5 (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log (p : ℝ)

private lemma choose_two_mul_add_one_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
  have hsum : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose (2 * m + 1) k) hsub
    rw [Finset.sum_pair (by omega)] at hle
    exact hle
  rw [Nat.sum_range_choose, ← hsymm] at hsum
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  omega

private lemma minFac_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    (p ^ r).minFac = p := by
  have hge2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow hr.ne' p)
  have h1 : (p ^ r).minFac.Prime := Nat.minFac_prime (by omega)
  have h2 : (p ^ r).minFac ∣ p := h1.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ r))
  rcases (Nat.dvd_prime hp).mp h2 with h | h
  · exact absurd h h1.ne_one
  · exact h

private lemma psi_interval_le_log_choose {n k : ℕ} (hk : 2 * k ≤ n)
    (hpos : 0 < Nat.choose n k) :
    psi n - psi (n - k) ≤ Real.log (Nat.choose n k : ℝ) := by
  have hk_le : k ≤ n := by omega
  have hsub : Finset.Icc 1 (n - k) ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega)
  have hdiff : psi n - psi (n - k) =
      ∑ m ∈ Finset.Ioc (n - k) n, ArithmeticFunction.vonMangoldt m := by
    unfold psi
    have hunion : Finset.Icc 1 n = Finset.Icc 1 (n - k) ∪ Finset.Ioc (n - k) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Ioc (n - k) n) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  rw [hdiff]
  have hlog_prod : Real.log (Nat.choose n k : ℝ) =
      ∑ p ∈ (Nat.choose n k).primeFactors,
        ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) := by
    have hne : Nat.choose n k ≠ 0 := hpos.ne'
    have hfac := Nat.prod_factorization_pow_eq_self hne
    have hcast : ((Nat.choose n k : ℕ) : ℝ) =
        ∏ p ∈ (Nat.choose n k).primeFactors, ((p : ℝ) ^ ((Nat.choose n k).factorization p)) := by
      conv_lhs => rw [← hfac]
      rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  rw [hlog_prod]
  let P := (Finset.Icc 1 n).filter Nat.Prime
  have hle_P : ∑ p ∈ (Nat.choose n k).primeFactors,
        ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) ≥
      ∑ p ∈ P, ∑ i ∈ (Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n),
        Real.log (p : ℝ) := by
    have hsub_pf : ∀ p ∈ P,
        (((Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n)).card : ℝ) *
          Real.log (p : ℝ) ≤
        ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_prime : p.Prime := hp.2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
      gcongr
      have hnb : Nat.log p n < n + 1 := lt_of_le_of_lt (Nat.log_le_self p n) (Nat.lt_succ_self n)
      rw [Nat.factorization_choose hp_prime hk_le hnb]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hk_lt : k < p ^ i := by omega
      have hnk_lt : n - k < p ^ i := hi.2.1
      rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hnk_lt]
      omega
    calc ∑ p ∈ P, ∑ i ∈ (Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n),
            Real.log (p : ℝ)
        = ∑ p ∈ P,
            (((Finset.Ico 1 (n + 1)).filter (fun i => n - k < p ^ i ∧ p ^ i ≤ n)).card : ℝ) *
              Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_le_sum hsub_pf
      _ = ∑ p ∈ (Nat.choose n k).primeFactors,
            ((Nat.choose n k).factorization p : ℝ) * Real.log (p : ℝ) := by
          refine (Finset.sum_subset ?_ ?_).symm
          · intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_Icc]
            have hp_pr := Nat.prime_of_mem_primeFactors hp
            have hdvd : p ∣ Nat.choose n k := Nat.dvd_of_mem_primeFactors hp
            have hch_dvd : Nat.choose n k ∣ n.factorial :=
              ⟨k.factorial * (n - k).factorial, by
                rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk_le]⟩
            have hle_n : p ≤ n := by
              by_contra hgt
              have hnd : ¬ p ∣ n.factorial := by
                rw [hp_pr.dvd_factorial]; omega
              exact hnd (hdvd.trans hch_dvd)
            exact ⟨⟨hp_pr.one_lt.le, hle_n⟩, hp_pr⟩
          · intro p hp hpnot
            simp only [P, Finset.mem_filter] at hp
            have h0 : (Nat.choose n k).factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hpnot (Nat.mem_primeFactors.mpr ⟨hp.2, hdvd, hpos.ne'⟩)
            simp [h0]
  refine le_trans ?_ hle_P
  rw [Finset.sum_sigma']
  have hvm_sum : ∑ m ∈ Finset.Ioc (n - k) n, ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ (Finset.Ioc (n - k) n).filter IsPrimePow, Real.log (m.minFac : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => by rw [ArithmeticFunction.vonMangoldt_apply]
  rw [hvm_sum]
  refine le_of_eq (Finset.sum_nbij'
    (fun m => ⟨m.minFac, Nat.log m.minFac m⟩)
    (fun pi => pi.1 ^ pi.2)
    ?_ ?_ ?_ ?_ ?_)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    rcases hm with ⟨⟨h1, h2⟩, hpp⟩
    obtain ⟨p, r, hp_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hmf : (p ^ r).minFac = p := minFac_prime_pow hp_p hr_pos
    have hlog : Nat.log p (p ^ r) = r := Nat.log_pow hp_p.one_lt r
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    rw [hmf, hlog]
    have hp_le : p ≤ n := le_trans (Nat.le_self_pow hr_pos.ne' p) h2
    have hr_le : r < n + 1 := by
      have : r < p ^ r := Nat.lt_pow_self hp_p.one_lt
      omega
    exact ⟨⟨⟨hp_p.one_lt.le, hp_le⟩, hp_p⟩, ⟨⟨hr_pos, hr_le⟩, h1, h2⟩⟩
  · intro pi hpi
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hpi
    rcases hpi with ⟨⟨_, hp_p⟩, ⟨⟨hi1, _⟩, h1, h2⟩⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨h1, h2⟩, hp_p.isPrimePow.pow (by omega)⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨p, r, hp_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hm.2
    have hmf : (p ^ r).minFac = p := minFac_prime_pow hp_p hr_pos
    rw [hmf, Nat.log_pow hp_p.one_lt r]
  · intro pi hpi
    simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hpi
    rcases hpi with ⟨⟨_, hp_p⟩, ⟨⟨hi1, _⟩, _, _⟩⟩
    have hmf : (pi.1 ^ pi.2).minFac = pi.1 := minFac_prime_pow hp_p (by omega)
    ext
    · exact hmf
    · dsimp; rw [hmf, Nat.log_pow hp_p.one_lt pi.2]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    rfl

theorem psi_le_cheb (N : ℕ) : psi N ≤ (2 * Real.log 2) * (N : ℝ) := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [psi]
    by_cases h1 : n = 1
    · subst h1; simp [psi, ArithmeticFunction.vonMangoldt_apply_one]
      exact Real.log_nonneg (by norm_num)
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_eq : n = 2 * m := by omega
      have hm_lt : m < n := by omega
      have hih := ih m hm_lt
      have hcb : Nat.choose (2 * m) m ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
      have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
      have hint := psi_interval_le_log_choose (n := 2 * m) (k := m) (by omega) hpos
      have hsub_m : 2 * m - m = m := by omega
      rw [hsub_m] at hint
      have hlog : Real.log (Nat.choose (2 * m) m : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
        have hle : (Nat.choose (2 * m) m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hcb
        calc Real.log (Nat.choose (2 * m) m : ℝ)
            ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log (by exact_mod_cast hpos) hle
          _ = (m : ℝ) * Real.log 4 := Real.log_pow 4 m
          _ = (m : ℝ) * Real.log ((2 : ℝ) ^ 2) := by norm_num
          _ = (2 * Real.log 2) * (m : ℝ) := by rw [Real.log_pow]; push_cast; ring
      rw [hm_eq]; push_cast; linarith
    · have hm_eq : n = 2 * m + 1 := by omega
      have hm_lt : m + 1 < n := by omega
      have hih := ih (m + 1) hm_lt
      have hcb : Nat.choose (2 * m + 1) m ≤ 4 ^ m := choose_two_mul_add_one_le_four_pow m
      have hpos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
      have hint := psi_interval_le_log_choose (n := 2 * m + 1) (k := m) (by omega) hpos
      have hsub_m : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub_m] at hint
      have hlog : Real.log (Nat.choose (2 * m + 1) m : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
        have hle : (Nat.choose (2 * m + 1) m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hcb
        calc Real.log (Nat.choose (2 * m + 1) m : ℝ)
            ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log (by exact_mod_cast hpos) hle
          _ = (m : ℝ) * Real.log 4 := Real.log_pow 4 m
          _ = (m : ℝ) * Real.log ((2 : ℝ) ^ 2) := by norm_num
          _ = (2 * Real.log 2) * (m : ℝ) := by rw [Real.log_pow]; push_cast; ring
      rw [hm_eq]; push_cast at hih ⊢; linarith

-- ## 2. Prime-power difference `psi5 N - theta5 N ≤ N^(1/3) * log N`

theorem psi5_sub_theta5_le (N : ℕ) (hN : 1 ≤ N) :
    psi5 N - theta5 N ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) := by
  have hdiff : psi5 N - theta5 N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    unfold psi5 theta5
    have h1 : (Finset.Icc 1 N).filter (fun n => n % 8 = 5) =
        (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5) ∪
        (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5))
        ((Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.1
    rw [h1, Finset.sum_union hdisj]
    have hpr : ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5),
        ArithmeticFunction.vonMangoldt p =
        ∑ p ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n % 8 = 5), Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      exact ArithmeticFunction.vonMangoldt_apply_prime hp.2.1
    rw [hpr]; ring
  rw [hdiff]
  let S := (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime ∧ IsPrimePow n)
  have hsum_S : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n = ∑ n ∈ S, Real.log (n.minFac : ℝ) := by
    have hEq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime)).filter IsPrimePow,
          Real.log (n.minFac : ℝ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => by rw [ArithmeticFunction.vonMangoldt_apply]
    rw [hEq]
    congr 1; ext x; simp only [S, Finset.mem_filter]; tauto
  rw [hsum_S]
  let M := ⌊(N : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  let P3 := (Finset.Icc 2 M).filter Nat.Prime
  have hgroup : ∑ n ∈ S, Real.log (n.minFac : ℝ) ≤
      ∑ p ∈ P3, ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := P3)]
    · refine le_of_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n hn => ?_)
      simp only [Finset.mem_filter] at hn; rw [hn.2]
    · intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨_, hnN⟩, hn8, hnp, hpp⟩
      obtain ⟨p, r, hp_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      have hmf : (p ^ r).minFac = p := minFac_prime_pow hp_p hr_pos
      rw [hmf]
      have hr_ne1 : r ≠ 1 := by intro h1; subst h1; simp at hnp; exact hnp hp_p
      have hp_odd : p % 2 = 1 := by
        by_contra he
        have hp2 : p = 2 := by
          have := hp_p.eq_two_or_odd; omega
        subst hp2
        have : 2 ^ r % 8 = 0 ∨ 2 ^ r % 8 = 4 := by
          rcases r with _ | _ | _ | r'
          · omega
          · omega
          · right; norm_num
          · left; rw [show r' + 3 = 3 + r' by omega, pow_add]; norm_num
        omega
      have hr_ne2 : r ≠ 2 := by
        intro h2; subst h2
        have hsq : p ^ 2 % 8 = 1 := by
          obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
          rw [hq]
          obtain ⟨k, hk⟩ := Nat.even_mul_succ_self q
          have : (2 * q + 1) ^ 2 = 8 * k + 1 := by linarith
          omega
        omega
      have hr_ge3 : 3 ≤ r := by omega
      have hp3_le : p ^ 3 ≤ N := le_trans (Nat.pow_le_pow_right hp_p.pos hr_ge3) hnN
      have hp_le_M : p ≤ M := by
        refine Nat.le_floor ?_
        have h1 : ((p : ℝ) ^ (3 : ℝ)) ≤ (N : ℝ) := by
          have : (p : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hp3_le
          simpa [Real.rpow_natCast] using this
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rwa [← Real.rpow_mul hp0, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      simp only [P3, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_p.two_le, hp_le_M⟩, hp_p⟩
  refine le_trans hgroup ?_
  have heach : ∀ p ∈ P3,
      ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
    intro p hp
    simp only [P3, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.filter (fun n => n.minFac = p)).card ≤ Nat.log p N := by
      have hinj : (S.filter (fun n => n.minFac = p)).card ≤ (Finset.Icc 1 (Nat.log p N)).card := by
        refine Finset.card_le_card_of_injOn (fun n => Nat.log p n) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_Icc] at hn ⊢
          rcases hn with ⟨⟨⟨_, hnN⟩, _, _, hpp⟩, hmf⟩
          obtain ⟨q, r, hq_p, hr_pos, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
          have hqp : q = p := by
            rw [minFac_prime_pow hq_p hr_pos] at hmf; exact hmf
          subst hqp
          rw [Nat.log_pow hp.2.one_lt r]
          exact ⟨hr_pos, Nat.le_log_of_pow_le hp.2.one_lt hnN⟩
        · intro n1 hn1 n2 hn2 hEq
          simp only [Finset.mem_coe, Finset.mem_filter, S] at hn1 hn2
          obtain ⟨q1, r1, hq1, hr1, rfl⟩ := (isPrimePow_nat_iff _).mp hn1.1.2.2.2
          obtain ⟨q2, r2, hq2, hr2, rfl⟩ := (isPrimePow_nat_iff _).mp hn2.1.2.2.2
          have h1 : q1 = p := by rw [minFac_prime_pow hq1 hr1] at hn1; exact hn1.2
          have h2 : q2 = p := by rw [minFac_prime_pow hq2 hr2] at hn2; exact hn2.2
          subst h1; subst h2
          dsimp at hEq
          rw [Nat.log_pow hp.2.one_lt r1, Nat.log_pow hp.2.one_lt r2] at hEq
          rw [hEq]
      simpa using hinj
    have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
    have hlog_le : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
      have h1 : ((p : ℝ) ^ Nat.log p N) ≤ (N : ℝ) := by exact_mod_cast hpow
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h2
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    calc ((S.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ)
        ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by gcongr
      _ ≤ Real.log (N : ℝ) := hlog_le
  calc ∑ p ∈ P3, ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ)
      ≤ ∑ _p ∈ P3, Real.log (N : ℝ) := Finset.sum_le_sum heach
    _ = (P3.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) := by
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
        have hP3_le : P3.card ≤ M := by
          have : P3.card ≤ (Finset.Icc 2 M).card := Finset.card_filter_le _ _
          simp only [Nat.card_Icc] at this; omega
        have hM_le : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
        have hcardR : (P3.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
          le_trans (by exact_mod_cast hP3_le) hM_le
        gcongr

-- ## 3. Gaussian-Mellin inverse transform and elementary tail bound

noncomputable def wGauss (lam y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (Real.pi * lam))) *
    ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam))

lemma wGauss_nonneg {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : 0 ≤ wGauss lam y := by
  unfold wGauss
  have h1 : 0 ≤ 1 / (2 * Real.sqrt (Real.pi * lam)) := by positivity
  have h2 : 0 ≤ ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam)) :=
    setIntegral_nonneg measurableSet_Iic fun v _ => (Real.exp_pos _).le
  exact mul_nonneg h1 h2

lemma wGauss_le_one {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : wGauss lam y ≤ 1 := by
  unfold wGauss
  have hint : Integrable (fun v : ℝ => Real.exp (-(v ^ 2) / (4 * lam))) volume := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    simpa [div_eq_mul_inv, neg_mul, mul_comm] using integrable_exp_neg_mul_sq hb
  have hle : ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam)) ≤
      ∫ v : ℝ, Real.exp (-(v ^ 2) / (4 * lam)) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun v => (Real.exp_pos _).le)
  have htot : ∫ v : ℝ, Real.exp (-(v ^ 2) / (4 * lam)) = 2 * Real.sqrt (Real.pi * lam) := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have hg := integral_gaussian (1 / (4 * lam))
    have heq : (fun v : ℝ => Real.exp (-(v ^ 2) / (4 * lam))) =
        (fun v : ℝ => Real.exp (-(1 / (4 * lam)) * v ^ 2)) := by
      ext v; congr 1; ring
    rw [heq, hg]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show Real.pi / (1 / (4 * lam)) = 4 * (Real.pi * lam) by field_simp,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hpos : 0 < 2 * Real.sqrt (Real.pi * lam) := by positivity
  calc (1 / (2 * Real.sqrt (Real.pi * lam))) * ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam))
      ≤ (1 / (2 * Real.sqrt (Real.pi * lam))) * (2 * Real.sqrt (Real.pi * lam)) := by
        rw [← htot]; gcongr
    _ = 1 := by field_simp

lemma integral_exp_neg_sq_Ici_le {z : ℝ} (hz : 0 < z) :
    ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤ Real.exp (-(z ^ 2)) / (2 * z) := by
  have hint1 : IntegrableOn (fun y : ℝ => Real.exp (-(y ^ 2))) (Set.Ici z) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    simpa using h.integrableOn
  have hderiv : ∀ y : ℝ,
      HasDerivAt (fun u : ℝ => -(Real.exp (-(u ^ 2))) / (2 * z))
        ((y / z) * Real.exp (-(y ^ 2))) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).fun_neg
    have h2 := ((h1.exp).fun_neg).div_const (2 * z)
    have heq : -(Real.exp (-(y ^ 2)) * -(2 * y)) / (2 * z) = (y / z) * Real.exp (-(y ^ 2)) := by
      field_simp [hz.ne']
    rwa [heq] at h2
  have htend : Filter.Tendsto (fun u : ℝ => -(Real.exp (-(u ^ 2))) / (2 * z))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_neg_atBot_iff]
      exact Filter.tendsto_pow_atTop (by norm_num)
    simpa using (h0.neg).div_const (2 * z)
  have hint2_oi : IntegrableOn (fun y : ℝ => (y / z) * Real.exp (-(y ^ 2))) (Set.Ioi z) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv z).continuousAt.continuousWithinAt
      (fun y _ => hderiv y)
      (fun y hy => by
        have hy0 : 0 ≤ y := le_trans hz.le (Set.Ioi_subset_Ici_self hy)
        positivity)
      htend
  have hint2 : IntegrableOn (fun y : ℝ => (y / z) * Real.exp (-(y ^ 2))) (Set.Ici z) volume := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hle : ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤
      ∫ y in Set.Ici z, (y / z) * Real.exp (-(y ^ 2)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ici fun y hy => ?_
    have hyz : 1 ≤ y / z := (one_le_div hz).mpr hy
    have he : 0 ≤ Real.exp (-(y ^ 2)) := (Real.exp_pos _).le
    nlinarith
  have heval : ∫ y in Set.Ici z, (y / z) * Real.exp (-(y ^ 2)) = Real.exp (-(z ^ 2)) / (2 * z) := by
    rw [integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hderiv y) hint2_oi htend]
    ring
  linarith

lemma wGauss_mellin_eq {lam c a : ℝ} (hlam : 0 < lam) (hc : 0 < c) (ha : 0 < a) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, ((a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2) =
      (wGauss lam (Real.log a) : ℂ) := by
  have hinv : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I)⁻¹ =
      ∫ r in Set.Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
    intro t
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs_re : 0 < s.re := by simp [s, hc]
    have hs_ne : s ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re
    have hd : ∀ r : ℝ,
        HasDerivAt (fun u : ℝ => -Complex.exp (-(u : ℂ) * s) / s)
          (Complex.exp (-(r : ℂ) * s)) r := by
      intro r
      have h1 : HasDerivAt (fun u : ℝ => -(u : ℂ) * s) (-s) r := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := r)).fun_neg.mul_const s)
      have h2 := ((h1.cexp).fun_neg).div_const s
      have heq : -(Complex.exp (-(r : ℂ) * s) * -s) / s = Complex.exp (-(r : ℂ) * s) := by
        field_simp [hs_ne]
      rwa [heq] at h2
    have hint : IntegrableOn (fun r : ℝ => Complex.exp (-(r : ℂ) * s)) (Set.Ioi (0 : ℝ)) volume := by
      have hnorm : ∀ r : ℝ, ‖Complex.exp (-(r : ℂ) * s)‖ = Real.exp (-c * r) := by
        intro r; rw [Complex.norm_exp]; congr 1; simp [s]; ring
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0) ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by continuity))
      · exact Filter.Eventually.of_forall fun r => le_of_eq (hnorm r)
    have htend : Filter.Tendsto (fun u : ℝ => -Complex.exp (-(u : ℂ) * s) / s)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun u : ℝ => Complex.exp (-(u : ℂ) * s)) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun u : ℝ => ‖Complex.exp (-(u : ℂ) * s)‖) = fun u => Real.exp (-c * u) := by
          ext u; rw [Complex.norm_exp]; congr 1; simp [s]; ring
        rw [hnorm]
        exact Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id)
      simpa using (h0.neg).div_const s
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hint htend]
    simp [div_eq_mul_inv]
  -- Rewrite integrand as an integral over r ∈ Ioi 0 and swap via Fubini
  set F : ℝ → ℝ → ℂ := fun t r =>
    Complex.exp ((((Real.log a - r : ℝ) : ℂ)) * ((c : ℂ) + (t : ℂ) * I) +
      (lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2)
  have hrewrite : ∀ t : ℝ,
      ((a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ), F t r := by
    intro t
    have ha_cpow : (a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        Complex.exp ((Real.log a : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), ← Complex.ofReal_log ha.le,
        mul_comm]
    rw [div_eq_mul_inv, hinv t, ← integral_const_mul, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [ha_cpow, ← Complex.exp_add, ← Complex.exp_add]
    dsimp [F]; congr 1; push_cast; ring
  simp_rw [hrewrite]
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hnorm : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖ =
        Real.exp (Real.log a * c + lam * c ^ 2) * Real.exp (-lam * p.1 ^ 2) * Real.exp (-c * p.2) := by
      intro ⟨t, r⟩
      dsimp [Function.uncurry, F]
      rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      ring
    have hbound_int : Integrable (fun p : ℝ × ℝ =>
        (Real.exp (Real.log a * c + lam * c ^ 2) * Real.exp (-lam * p.1 ^ 2)) *
          Real.exp (-c * p.2)) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      ((integrable_exp_neg_mul_sq hlam).const_mul _).mul_prod
        (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0)
    refine hbound_int.mono' (Continuous.aestronglyMeasurable (by
      change Continuous fun p : ℝ × ℝ => F p.1 p.2
      dsimp [F]; continuity)) ?_
    exact Filter.Eventually.of_forall fun p => le_of_eq (hnorm p)
  rw [MeasureTheory.integral_integral_swap hF_int]
  -- Evaluate inner t-integral via fourierIntegral_gaussian!
  have hinner : ∀ r : ℝ,
      ∫ t : ℝ, F t r =
        ((Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) : ℝ) : ℂ) := by
    intro r
    set v : ℝ := Real.log a - r
    have hsplit : ∀ t : ℝ, F t r =
        Complex.exp (((v * c + lam * c ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (I * ((v + 2 * lam * c : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) := by
      intro t
      dsimp [F]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      change (v : ℂ) * ((c : ℂ) + (t : ℂ) * I) + (lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2 = _
      push_cast; ring_nf; simp [I_sq]; ring
    simp_rw [hsplit]
    rw [integral_const_mul, fourierIntegral_gaussian (by simpa using hlam)]
    have hpi_sqrt : ((Real.pi : ℂ) / (lam : ℂ)) ^ ((1 : ℂ) / 2) =
        ((Real.sqrt (Real.pi / lam) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [hpi_sqrt, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    have hexp_eq : -((v + 2 * lam * c : ℝ) : ℂ) ^ 2 / (4 * (lam : ℂ)) +
        ((v * c + lam * c ^ 2 : ℝ) : ℂ) = ((-(v ^ 2) / (4 * lam) : ℝ) : ℂ) := by
      push_cast; field_simp [hlam.ne']; ring
    rw [hexp_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  simp_rw [hinner]
  have hofReal : ∫ r in Set.Ioi (0 : ℝ),
        ((Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) : ℝ) : ℂ) =
      ((∫ r in Set.Ioi (0 : ℝ),
        Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [hofReal]
  -- Substitute v = log a - r on r ∈ Ioi 0 → v ∈ Iio (log a)
  have hsub : ∫ r in Set.Ioi (0 : ℝ),
        Real.sqrt (Real.pi / lam) * Real.exp (-((Real.log a - r) ^ 2) / (4 * lam)) =
      Real.sqrt (Real.pi / lam) * ∫ v in Set.Iic (Real.log a), Real.exp (-(v ^ 2) / (4 * lam)) := by
    rw [integral_const_mul]
    congr 1
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Iio]
    have hind : (fun r : ℝ => (Set.Ioi (0 : ℝ)).indicator
        (fun x => Real.exp (-((Real.log a - x) ^ 2) / (4 * lam))) r) =
      (fun r : ℝ => (Set.Iio (Real.log a)).indicator
        (fun v => Real.exp (-(v ^ 2) / (4 * lam))) (Real.log a - r)) := by
      ext r
      by_cases hr : 0 < r
      · have h2 : Real.log a - r < Real.log a := by linarith
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr), Set.indicator_of_mem (Set.mem_Iio.mpr h2)]
      · have h2 : ¬ Real.log a - r < Real.log a := by linarith
        rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hr), Set.indicator_of_notMem (mt Set.mem_Iio.mp h2)]
    rw [hind, MeasureTheory.integral_sub_left_eq_self]
  rw [hsub]
  unfold wGauss
  push_cast
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / lam) / (2 * Real.pi) =
      1 / (2 * Real.sqrt (Real.pi * lam)) := by
    rw [Real.sqrt_div hpi_pos.le, Real.sqrt_mul hpi_pos.le]
    have h1 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
    have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hs2 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [hpi_pos.ne', hs1, hs2]
    nlinarith [h1]
  have hsqrtC : ((Real.sqrt (Real.pi / lam) / (2 * Real.pi) : ℝ) : ℂ) =
      ((1 / (2 * Real.sqrt (Real.pi * lam)) : ℝ) : ℂ) := by rw [hsqrt]
  push_cast at hsqrtC
  calc (1 / (2 * (Real.pi : ℂ))) *
        ((Real.sqrt (Real.pi / lam) : ℂ) *
          ((∫ v in Set.Iic (Real.log a), Real.exp (-(v ^ 2) / (4 * lam)) : ℝ) : ℂ))
      = ((Real.sqrt (Real.pi / lam) : ℂ) / (2 * (Real.pi : ℂ))) *
          ((∫ v in Set.Iic (Real.log a), Real.exp (-(v ^ 2) / (4 * lam)) : ℝ) : ℂ) := by ring
    _ = _ := by rw [hsqrtC]

lemma wGauss_eq_Ici {lam y : ℝ} :
    wGauss lam y = (1 / (2 * Real.sqrt (Real.pi * lam))) *
      ∫ s in Set.Ici (-y), Real.exp (-(s ^ 2) / (4 * lam)) := by
  unfold wGauss
  congr 1
  rw [← MeasureTheory.integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_indicator measurableSet_Ici]
  have hind : (fun s : ℝ => (Set.Ici (-y)).indicator (fun u => Real.exp (-(u ^ 2) / (4 * lam))) s) =
      (fun s : ℝ => (Set.Iic y).indicator (fun v => Real.exp (-(v ^ 2) / (4 * lam))) (0 - s)) := by
    ext s
    by_cases hs : -y ≤ s
    · have h2 : 0 - s ≤ y := by linarith
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs), Set.indicator_of_mem (Set.mem_Iic.mpr h2)]
      ring_nf
    · have h2 : ¬ 0 - s ≤ y := by linarith
      rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hs), Set.indicator_of_notMem (mt Set.mem_Iic.mp h2)]
  rw [hind, MeasureTheory.integral_sub_left_eq_self]

lemma sum_vonMangoldt_wGauss_tail_le {lam α x : ℝ}
    (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α < 1) (hx : 1 ≤ x)
    (hz : 0 < (Real.log (1 / α) - 2 * lam) / (2 * Real.sqrt lam)) :
    let u := α * x
    let z := (Real.log (1 / α) - 2 * lam) / (2 * Real.sqrt lam)
    ∀ M : ℕ, ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) ≤
      (Real.log 2 / Real.sqrt Real.pi) * u * Real.exp lam * Real.exp (-(z ^ 2)) / z := by
  intro u z M
  have hu_pos : 0 < u := by positivity
  set s0 : ℝ := Real.log (1 / α)
  have hs0_eq : s0 = Real.log (x / u) := by
    dsimp [s0, u]; congr 1; field_simp [hx, hα0.ne']
  have hterm : ∀ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) =
      (1 / (2 * Real.sqrt (Real.pi * lam))) *
        ∫ s in Set.Ici s0,
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
            Real.exp (-(s ^ 2) / (4 * lam)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by linarith) hn.2
    rw [wGauss_eq_Ici]
    have hneg_log : -Real.log (u / (n : ℝ)) = Real.log ((n : ℝ) / u) := by
      rw [Real.log_div hu_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hu_pos.ne']; ring
    rw [hneg_log]
    have hle_s0 : s0 ≤ Real.log ((n : ℝ) / u) := by
      rw [hs0_eq]
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hn.2.le hu_pos.le)
    have hsplit : ∫ s in Set.Ici s0,
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
            Real.exp (-(s ^ 2) / (4 * lam)) =
        ArithmeticFunction.vonMangoldt n *
          ∫ s in Set.Ici (Real.log ((n : ℝ) / u)), Real.exp (-(s ^ 2) / (4 * lam)) := by
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ici,
          ← MeasureTheory.integral_indicator measurableSet_Ici]
      congr 1; ext s
      by_cases hs : Real.log ((n : ℝ) / u) ≤ s
      · have hs1 : s0 ≤ s := le_trans hle_s0 hs
        have hns : (n : ℝ) ≤ u * Real.exp s := by
          have := Real.exp_le_exp.mpr hs
          rw [Real.exp_log (by positivity), div_le_iff₀ hu_pos] at this
          linarith
        rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs1), Set.indicator_of_mem (Set.mem_Ici.mpr hs),
          if_pos hns]
      · by_cases hs1 : s0 ≤ s
        · have hns : ¬ (n : ℝ) ≤ u * Real.exp s := by
            intro hle
            apply hs
            rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hu_pos]
            linarith
          rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs1),
            Set.indicator_of_notMem (mt Set.mem_Ici.mp hs), if_neg hns, zero_mul]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hs1),
            Set.indicator_of_notMem (mt Set.mem_Ici.mp hs)]
    rw [hsplit]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hint_g : IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2) / (4 * lam))) (Set.Ici s0) volume := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have h := integrable_exp_neg_mul_sq hb
    have heq : (fun s : ℝ => Real.exp (-(s ^ 2) / (4 * lam))) =
        (fun s : ℝ => Real.exp (-(1 / (4 * lam)) * s ^ 2)) := by ext s; congr 1; ring
    rw [heq]; exact h.integrableOn
  have hint_n : ∀ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      IntegrableOn (fun s : ℝ =>
        (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
          Real.exp (-(s ^ 2) / (4 * lam))) (Set.Ici s0) volume := by
    intro n _
    refine (hint_g.const_mul (ArithmeticFunction.vonMangoldt n)).mono' ?_ ?_
    · have hm1 : Measurable fun s : ℝ => (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) :=
        Measurable.ite (measurableSet_le measurable_const (measurable_const.mul Real.measurable_exp))
          measurable_const measurable_const
      exact (hm1.mul (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s => ?_
      have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have he : 0 ≤ Real.exp (-(s ^ 2) / (4 * lam)) := (Real.exp_pos _).le
      split_ifs <;> simp [abs_of_nonneg, mul_nonneg, hvm, he]
  rw [← integral_finsetSum _ hint_n]
  have hint_rhs : IntegrableOn (fun s : ℝ =>
      (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam))) (Set.Ici s0) volume := by
    have hshift : (fun s : ℝ =>
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam))) =
      fun s => ((2 * Real.log 2) * u * Real.exp lam) *
        Real.exp (-(1 / (4 * lam)) * (s - 2 * lam) ^ 2) := by
      ext s
      have he : Real.exp s * Real.exp (-(s ^ 2) / (4 * lam)) =
          Real.exp lam * Real.exp (-(1 / (4 * lam)) * (s - 2 * lam) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hlam.ne']; ring
      linear_combination (2 * Real.log 2 * u) * he
    rw [hshift]
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have h1 : Integrable (fun s : ℝ => Real.exp (-(1 / (4 * lam)) * (s - 2 * lam) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hb).comp_sub_right (2 * lam)
    exact (h1.const_mul _).integrableOn
  have hmono_int : ∫ s in Set.Ici s0,
        ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) *
            Real.exp (-(s ^ 2) / (4 * lam)) ≤
      ∫ s in Set.Ici s0,
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam)) := by
    refine setIntegral_mono_on (integrable_finsetSum _ hint_n) hint_rhs measurableSet_Ici fun s _ => ?_
    rw [← Finset.sum_mul]
    have he : 0 ≤ Real.exp (-(s ^ 2) / (4 * lam)) := (Real.exp_pos _).le
    gcongr
    have hsum_le_psi : ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
          (if (n : ℝ) ≤ u * Real.exp s then ArithmeticFunction.vonMangoldt n else 0) ≤
        psi ⌊u * Real.exp s⌋₊ := by
      rw [← Finset.sum_filter]
      unfold psi
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro n hn
      simp only [Finset.mem_filter] at hn
      simp only [Finset.mem_Icc]
      have hn1 : 1 ≤ n := by
        have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hx hn.1.2
        exact_mod_cast this.le
      exact ⟨hn1, Nat.le_floor hn.2⟩
    have hcheb := psi_le_cheb ⌊u * Real.exp s⌋₊
    have hfl : (⌊u * Real.exp s⌋₊ : ℝ) ≤ u * Real.exp s := Nat.floor_le (by positivity)
    have hlog2_nn : 0 ≤ 2 * Real.log 2 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
    nlinarith
  have hconst_nn : 0 ≤ 1 / (2 * Real.sqrt (Real.pi * lam)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hmono_int hconst_nn
  refine le_trans h1 ?_
  have hshift_eq : ∫ s in Set.Ici s0,
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam)) =
      (2 * Real.log 2) * u * Real.exp lam * (2 * Real.sqrt lam) *
        ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) := by
    have hrew : (fun s : ℝ =>
        (2 * Real.log 2) * (u * Real.exp s) * Real.exp (-(s ^ 2) / (4 * lam))) =
      fun s => ((2 * Real.log 2) * u * Real.exp lam) *
        Real.exp (-(((s - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) := by
      ext s
      have hs2 : (2 * Real.sqrt lam) ^ 2 = 4 * lam := by
        rw [mul_pow, Real.sq_sqrt hlam.le]; ring
      have he : Real.exp s * Real.exp (-(s ^ 2) / (4 * lam)) =
          Real.exp lam * Real.exp (-(((s - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        rw [div_pow, hs2]; field_simp [hlam.ne']; ring
      linear_combination (2 * Real.log 2 * u) * he
    rw [hrew, integral_const_mul]
    have hsc : ∫ s in Set.Ici s0, Real.exp (-(((s - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) =
        (2 * Real.sqrt lam) * ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) := by
      set a : ℝ := (2 * Real.sqrt lam)⁻¹
      have ha_pos : 0 < a := by positivity
      rw [← MeasureTheory.integral_indicator measurableSet_Ici,
          ← MeasureTheory.integral_indicator measurableSet_Ici]
      have hind : (fun s : ℝ => (Set.Ici s0).indicator
            (fun r => Real.exp (-(((r - 2 * lam) / (2 * Real.sqrt lam)) ^ 2))) s) =
          (fun s : ℝ => (Set.Ici z).indicator (fun y => Real.exp (-(y ^ 2)))
            (a * (s - 2 * lam))) := by
        ext s
        have hlin : a * (s - 2 * lam) = (s - 2 * lam) / (2 * Real.sqrt lam) := by
          dsimp [a]; ring
        rw [hlin]
        have hiff : s0 ≤ s ↔ z ≤ (s - 2 * lam) / (2 * Real.sqrt lam) := by
          dsimp [z, s0]
          have hpos2 : 0 < 2 * Real.sqrt lam := by positivity
          rw [div_le_div_iff_of_pos_right hpos2]; constructor <;> intro h <;> linarith
        by_cases hs : s0 ≤ s
        · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs),
            Set.indicator_of_mem (Set.mem_Ici.mpr (hiff.mp hs))]
        · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hs),
            Set.indicator_of_notMem (mt Set.mem_Ici.mp (mt hiff.mpr hs))]
      rw [hind,
        MeasureTheory.integral_sub_right_eq_self
          (fun r : ℝ => (Set.Ici z).indicator (fun y => Real.exp (-(y ^ 2))) (a * r)) (2 * lam),
        Measure.integral_comp_mul_left (g := fun y => (Set.Ici z).indicator (fun y => Real.exp (-(y ^ 2))) y) a]
      simp [a, smul_eq_mul]
    rw [hsc]; ring
  rw [hshift_eq, ← mul_assoc]
  have htail : ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤ Real.exp (-(z ^ 2)) / (2 * z) :=
    integral_exp_neg_sq_Ici_le hz
  have hfac_nn : 0 ≤ (1 / (2 * Real.sqrt (Real.pi * lam))) *
      ((2 * Real.log 2) * u * Real.exp lam * (2 * Real.sqrt lam)) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have h2 := mul_le_mul_of_nonneg_left htail hfac_nn
  refine le_trans h2 (le_of_eq ?_)
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp [hs1, hs2, hz_ne]

end B5Step4A


open scoped Real ComplexConjugate
open MeasureTheory Complex

namespace B5Step4C

-- ## 1. Rectangle boundary integrals and Cauchy pole formula

noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  ((∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I))) +
  I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
    (by simpa [Complex.add_re, Complex.add_im] using hf)
  simpa [rectIntegral, Complex.add_re, Complex.add_im, smul_eq_mul] using h

lemma rectIntegral_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectIntegral (fun z => k * f z) a b c d = k * rectIntegral f a b c d := by
  unfold rectIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_split_x {f : ℂ → ℂ} {a m b c d : ℝ}
    (hfc : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume a m)
    (hfc2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume m b)
    (hfd : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume a m)
    (hfd2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume m b) :
    rectIntegral f a b c d = rectIntegral f a m c d + rectIntegral f m b c d := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hfc hfc2,
      ← intervalIntegral.integral_add_adjacent_intervals hfd hfd2]
  ring

lemma rectIntegral_split_y {f : ℂ → ℂ} {a b c m d : ℝ}
    (hfb : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume c m)
    (hfb2 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume m d)
    (hfa : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume c m)
    (hfa2 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume m d) :
    rectIntegral f a b c d = rectIntegral f a b c m + rectIntegral f a b m d := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hfb hfb2,
      ← intervalIntegral.integral_add_adjacent_intervals hfa hfa2]
  ring

lemma rectIntegral_shift_inv (z0 : ℂ) (ε : ℝ) :
    rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) (z0.im - ε) (z0.im + ε) =
    rectIntegral (fun w : ℂ => w⁻¹) (-ε) ε (-ε) ε := by
  unfold rectIntegral
  have h1 : ∀ y : ℝ, ∫ x in (z0.re - ε)..(z0.re + ε), (((x : ℂ) + ((z0.im + y : ℝ) : ℂ) * I) - z0)⁻¹ =
      ∫ u in (-ε)..ε, ((u : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro y
    have hc := intervalIntegral.integral_comp_add_right
      (f := fun x : ℝ => (((x : ℂ) + ((z0.im + y : ℝ) : ℂ) * I) - z0)⁻¹) (a := -ε) (b := ε) z0.re
    rw [show -ε + z0.re = z0.re - ε by ring, show ε + z0.re = z0.re + ε by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    apply Complex.ext
    · simp
    · simp
  have h2 : ∀ x : ℝ, ∫ y in (z0.im - ε)..(z0.im + ε), ((((z0.re + x : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹ =
      ∫ v in (-ε)..ε, ((x : ℂ) + (v : ℂ) * I)⁻¹ := by
    intro x
    have hc := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => ((((z0.re + x : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹) (a := -ε) (b := ε) z0.im
    rw [show -ε + z0.im = z0.im - ε by ring, show ε + z0.im = z0.im + ε by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1
    apply Complex.ext
    · simp
    · simp
  have h1b : ∫ x in (z0.re - ε)..(z0.re + ε), (((x : ℂ) + ((z0.im - ε : ℝ) : ℂ) * I) - z0)⁻¹ =
      ∫ u in (-ε)..ε, ((u : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using h1 (-ε)
  have h2l : ∫ y in (z0.im - ε)..(z0.im + ε), ((((z0.re - ε : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹ =
      ∫ v in (-ε)..ε, (((-ε : ℝ) : ℂ) + (v : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using h2 (-ε)
  rw [h1b, h1 ε, h2 ε, h2l]

lemma rectIntegral_inv_square {ε : ℝ} (hε : 0 < ε) :
    rectIntegral (fun w : ℂ => w⁻¹) (-ε) ε (-ε) ε = 2 * (Real.pi : ℂ) * I := by
  unfold rectIntegral
  have hcont_h : ∀ (s : ℝ), s ≠ 0 → ContinuousOn (fun x : ℝ => (((x : ℂ) + (s : ℂ) * I)⁻¹)) (Set.uIcc (-ε) ε) := by
    intro s hs x _
    refine ContinuousAt.continuousWithinAt ((ContinuousAt.inv₀ (by fun_prop) ?_))
    intro h0; have := congrArg Complex.im h0; simp at this; exact hs this
  have hcont_v : ∀ (s : ℝ), s ≠ 0 → ContinuousOn (fun y : ℝ => (((s : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-ε) ε) := by
    intro s hs y _
    refine ContinuousAt.continuousWithinAt ((ContinuousAt.inv₀ (by fun_prop) ?_))
    intro h0; have := congrArg Complex.re h0; simp at this; exact hs this
  have hhoriz : (∫ x in (-ε)..ε, (((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹)) -
      (∫ x in (-ε)..ε, (((x : ℂ) + (ε : ℂ) * I)⁻¹)) =
      2 * I * ∫ x in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (hcont_h (-ε) (by linarith)).intervalIntegrable
      (hcont_h ε hε.ne').intervalIntegrable, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
    have h1 : (x : ℂ) - (ε : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h2 : (x : ℂ) + (ε : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h3 : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast at this; exact this
    have hrew : (x : ℂ) + ((-ε : ℝ) : ℂ) * I = (x : ℂ) - (ε : ℂ) * I := by push_cast; ring
    have hprod : ((x : ℂ) - (ε : ℂ) * I) * ((x : ℂ) + (ε : ℂ) * I) = (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 := by
      linear_combination -(ε : ℂ) ^ 2 * I_sq
    rw [hrew, inv_sub_inv h1 h2, hprod]
    push_cast; field_simp [h3]; ring
  have hvert : I * (∫ y in (-ε)..ε, (((ε : ℂ) + (y : ℂ) * I)⁻¹)) -
      I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) =
      2 * I * ∫ y in (-ε)..ε, ((ε / (y ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont_v ε hε.ne').intervalIntegrable
      (hcont_v (-ε) (by linarith)).intervalIntegrable, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hpos : 0 < y ^ 2 + ε ^ 2 := by positivity
    have h1 : (ε : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : -(ε : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h3 : (y : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : ((y ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast at this; exact this
    have hrew : ((-ε : ℝ) : ℂ) + (y : ℂ) * I = -(ε : ℂ) + (y : ℂ) * I := by push_cast; ring
    have hprod : ((ε : ℂ) + (y : ℂ) * I) * (-(ε : ℂ) + (y : ℂ) * I) = -((y : ℂ) ^ 2 + (ε : ℂ) ^ 2) := by
      linear_combination (y : ℂ) ^ 2 * I_sq
    rw [hrew, inv_sub_inv h1 h2, hprod]
    push_cast; field_simp [h3]; ring
  have harctan : ∫ x in (-ε)..ε, (ε / (x ^ 2 + ε ^ 2)) = Real.pi / 2 := by
    have hd : ∀ x ∈ Set.uIcc (-ε) ε,
        HasDerivAt (fun u : ℝ => Real.arctan (u / ε)) (ε / (x ^ 2 + ε ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => u / ε) (1 / ε) x := by
        simpa using (hasDerivAt_id x).div_const ε
      have h2 := (Real.hasDerivAt_arctan (x / ε)).comp x h1
      have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
      have heq : 1 / (1 + (x / ε) ^ 2) * (1 / ε) = ε / (x ^ 2 + ε ^ 2) := by
        field_simp [hε.ne', hpos.ne']; ring
      rwa [heq] at h2
    have hc : ContinuousOn (fun x : ℝ => ε / (x ^ 2 + ε ^ 2)) (Set.uIcc (-ε) ε) := by
      intro x _
      exact (ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    rw [div_self hε.ne', neg_div, div_self hε.ne', Real.arctan_neg, Real.arctan_one]
    ring
  have hofReal : ∫ x in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, harctan]
  calc (((∫ x in (-ε)..ε, ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹) -
          (∫ x in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹)) +
          I * (∫ y in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹)) -
          I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹)
      = ((∫ x in (-ε)..ε, ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹) -
          (∫ x in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹)) +
          (I * (∫ y in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹) -
          I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹)) := by ring
    _ = 2 * I * ((Real.pi / 2 : ℝ) : ℂ) + 2 * I * ((Real.pi / 2 : ℝ) : ℂ) := by
        rw [hhoriz, hvert, hofReal]
    _ = 2 * (Real.pi : ℂ) * I := by push_cast; ring

lemma rectIntegral_inv_sub {a b c d : ℝ} {z0 : ℂ}
    (hx1 : a < z0.re) (hx2 : z0.re < b) (hy1 : c < z0.im) (hy2 : z0.im < d) :
    rectIntegral (fun z : ℂ => (z - z0)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  obtain ⟨ε, hε, hxL, hxR, hyB, hyT⟩ :
      ∃ ε : ℝ, 0 < ε ∧ a < z0.re - ε ∧ z0.re + ε < b ∧ c < z0.im - ε ∧ z0.im + ε < d := by
    refine ⟨min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : 0 < min (z0.re - a) (b - z0.re) := lt_min (by linarith) (by linarith)
      have h2 : 0 < min (z0.im - c) (d - z0.im) := lt_min (by linarith) (by linarith)
      have h3 := lt_min h1 h2; linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ z0.re - a :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ b - z0.re :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ z0.im - c :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ d - z0.im :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  have hdiff_avoid : ∀ x1 x2 y1 y2 : ℝ, z0 ∉ Set.uIcc x1 x2 ×ℂ Set.uIcc y1 y2 →
      rectIntegral (fun z : ℂ => (z - z0)⁻¹) x1 x2 y1 y2 = 0 := by
    intro x1 x2 y1 y2 hnot
    refine rectIntegral_eq_zero_of_differentiableOn fun z hz => ?_
    have hne : z - z0 ≠ 0 := sub_ne_zero.mpr (fun h => hnot (h ▸ hz))
    exact ((differentiableAt_id.sub (differentiableAt_const z0)).inv hne).differentiableWithinAt
  have hint_h : ∀ y : ℝ, y ≠ z0.im → ∀ x1 x2 : ℝ,
      IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I) - z0)⁻¹) volume x1 x2 := by
    intro y hy x1 x2
    refine ContinuousOn.intervalIntegrable fun x _ => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_
    have := congrArg Complex.im h0; simp at this; exact hy (by linarith)
  have hint_v : ∀ x : ℝ, x ≠ z0.re → ∀ y1 y2 : ℝ,
      IntervalIntegrable (fun y : ℝ => (((x : ℂ) + (y : ℂ) * I) - z0)⁻¹) volume y1 y2 := by
    intro x hx y1 y2
    refine ContinuousOn.intervalIntegrable fun y _ => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_
    have := congrArg Complex.re h0; simp at this; exact hx (by linarith)
  have hleft : rectIntegral (fun z : ℂ => (z - z0)⁻¹) a (z0.re - ε) c d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have hre := hm.1; rw [Set.uIcc_of_le hxL.le] at hre; linarith [hre.2])
  have hright : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re + ε) b c d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have hre := hm.1; rw [Set.uIcc_of_le hxR.le] at hre; linarith [hre.1])
  have hbot : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) c (z0.im - ε) = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have him := hm.2; rw [Set.uIcc_of_le hyB.le] at him; linarith [him.2])
  have htop : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) (z0.im + ε) d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have him := hm.2; rw [Set.uIcc_of_le hyT.le] at him; linarith [him.1])
  have hs1 := rectIntegral_split_x (f := fun z : ℂ => (z - z0)⁻¹) (a := a) (m := z0.re - ε) (b := b)
    (c := c) (d := d) (hint_h c (by linarith) _ _) (hint_h c (by linarith) _ _)
    (hint_h d (by linarith) _ _) (hint_h d (by linarith) _ _)
  have hs2 := rectIntegral_split_x (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (m := z0.re + ε) (b := b)
    (c := c) (d := d) (hint_h c (by linarith) _ _) (hint_h c (by linarith) _ _)
    (hint_h d (by linarith) _ _) (hint_h d (by linarith) _ _)
  have hs3 := rectIntegral_split_y (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (b := z0.re + ε)
    (c := c) (m := z0.im - ε) (d := d) (hint_v (z0.re + ε) (by linarith) _ _)
    (hint_v (z0.re + ε) (by linarith) _ _) (hint_v (z0.re - ε) (by linarith) _ _)
    (hint_v (z0.re - ε) (by linarith) _ _)
  have hs4 := rectIntegral_split_y (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (b := z0.re + ε)
    (c := z0.im - ε) (m := z0.im + ε) (d := d) (hint_v (z0.re + ε) (by linarith) _ _)
    (hint_v (z0.re + ε) (by linarith) _ _) (hint_v (z0.re - ε) (by linarith) _ _)
    (hint_v (z0.re - ε) (by linarith) _ _)
  rw [hs1, hleft, zero_add, hs2, hright, add_zero, hs3, hbot, zero_add, hs4, htop, add_zero,
      rectIntegral_shift_inv z0 ε, rectIntegral_inv_square hε]

-- ## 2. Zero-factoring and Argument Principle for rectangles

lemma factor_zero_dslope {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {z0 : ℂ} (hz0 : z0 ∈ U) (hnot : ¬ ∀ᶠ z in nhds z0, f z = 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g U ∧ g z0 ≠ 0 ∧
      ∀ z ∈ U, f z = (z - z0) ^ m * g z := by
  have hind : ∀ (k : ℕ) (F : ℂ → ℂ), DifferentiableOn ℂ F U →
      (∀ j < k, iteratedDeriv j F z0 = 0) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
        (∀ z ∈ U, F z = (z - z0) ^ k * G z) ∧
        iteratedDeriv k F z0 = (k.factorial : ℂ) * G z0 := by
    intro k
    induction k with
    | zero =>
      intro F hF _
      exact ⟨F, hF, fun z _ => by simp, by simp⟩
    | succ k ih =>
      intro F hF hzero
      have hFz0 : F z0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ k)
      set F1 := dslope F z0
      have hF1_diff : DifferentiableOn ℂ F1 U := (differentiableOn_dslope (hU.mem_nhds hz0)).mpr hF
      have hF_eq : ∀ z, F z = (z - z0) * F1 z := fun z => by
        have := sub_smul_dslope F z0 z
        simp only [smul_eq_mul, hFz0, sub_zero] at this
        exact this.symm
      have hleib : ∀ j : ℕ, iteratedDeriv (j + 1) F z0 = ((j + 1 : ℕ) : ℂ) * iteratedDeriv j F1 z0 := by
        intro j
        have hF_fun : F = (fun z : ℂ => z - z0) * F1 := funext hF_eq
        rw [hF_fun]
        have han1 : AnalyticAt ℂ (fun z : ℂ => z - z0) z0 :=
          (differentiable_id.sub (differentiable_const z0)).analyticAt z0
        have han2 : AnalyticAt ℂ F1 z0 := (hF1_diff.analyticOnNhd hU) z0 hz0
        rw [iteratedDeriv_mul (han1.contDiffAt.of_le le_top) (han2.contDiffAt.of_le le_top)]
        have hlin_d : ∀ i : ℕ, iteratedDeriv i (fun z : ℂ => z - z0) z0 = if i = 1 then 1 else 0 := by
          intro i
          cases i with
          | zero => simp
          | succ i =>
            cases i with
            | zero =>
              simp only [iteratedDeriv_succ, iteratedDeriv_zero, ite_true]
              exact ((hasDerivAt_id z0).sub_const z0).deriv
            | succ i =>
              rw [if_neg (by omega)]
              have hd1 : deriv (fun z : ℂ => z - z0) = fun _ => (1 : ℂ) := by
                ext z; exact ((hasDerivAt_id z).sub_const z0).deriv
              rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', deriv_const']
              exact iteratedDeriv_const_zero
        rw [Finset.sum_eq_single 1]
        · simp [hlin_d 1]
        · intro i _ hi; simp [hlin_d i, hi]
        · intro h1; exfalso; apply h1; simp
      have hF1_zero : ∀ j < k, iteratedDeriv j F1 z0 = 0 := by
        intro j hj
        have h1 := hzero (j + 1) (by omega)
        rw [hleib j] at h1
        exact mul_left_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero j) : ((j + 1 : ℕ) : ℂ) ≠ 0)
          (by simpa using h1)
      obtain ⟨G, hG_diff, hG_eq, hG_id⟩ := ih F1 hF1_diff hF1_zero
      refine ⟨G, hG_diff, fun z hz => ?_, ?_⟩
      · rw [hF_eq z, hG_eq z hz, pow_succ']; ring
      · rw [hleib k, hG_id, Nat.factorial_succ]; push_cast; ring
  have hex_deriv : ∃ n : ℕ, iteratedDeriv n f z0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have han : AnalyticAt ℂ f z0 := (hf.analyticOnNhd hU) z0 hz0
    obtain ⟨p, r, hr⟩ := han
    have hcoeff : ∀ n : ℕ, p n (fun _ => 1) = 0 := by
      by_contra hne
      push Not at hne
      classical
      set m := Nat.find hne
      have hm_ne : p m (fun _ => 1) ≠ 0 := Nat.find_spec hne
      have hm_lt : ∀ j < m, p j (fun _ => 1) = 0 := fun j hj => by
        by_contra h; exact Nat.find_min hne hj h
      obtain ⟨G, hG_diff, hG_eq, _⟩ := hind (m + 1) f hf (fun j _ => hall j)
      -- Pick ρ > 0 with ρ < r and ball z0 ρ ⊆ U
      obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU z0 hz0
      obtain ⟨ρ, hρ_pos, hρ_lt_r, hρ_le_δ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (ENNReal.ofReal ρ) < r ∧ ρ ≤ δ := by
        rcases eq_or_ne r ⊤ with rfl | hrtop
        · exact ⟨δ / 2, by linarith, ENNReal.ofReal_lt_top, by linarith⟩
        · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.r_pos.ne' hrtop
          set ρ0 : ℝ := min (r.toReal / 2) (δ / 2)
          refine ⟨ρ0, lt_min (by linarith) (by linarith), ?_, le_trans (min_le_right _ _) (by linarith)⟩
          have h1 : ρ0 < r.toReal := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          rw [← ENNReal.ofReal_toReal hrtop]
          exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr h1
      -- Pick ρ2 = ρ/2 < ρ; since series converges at z0 + ρ, terms are bounded at ρ, hence summable at ρ/2!
      set ρ2 : ℝ := ρ / 2
      have hρ2_pos : 0 < ρ2 := by dsimp [ρ2]; linarith
      have hρ2_lt_ρ : ρ2 < ρ := by dsimp [ρ2]; linarith
      have hρ2_lt_r : ENNReal.ofReal ρ2 < r :=
        lt_trans ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hρ2_lt_ρ) hρ_lt_r
      have hρ2_le_δ : ρ2 ≤ δ := by linarith
      have hsumm_ρ2 : Summable (fun n : ℕ => ‖p n (fun _ => 1)‖ * ρ2 ^ n) := by
        have hmem_ρ : z0 + (ρ : ℂ) ∈ Metric.eball z0 r := by
          rw [Metric.mem_eball, edist_dist, Complex.dist_eq]
          simpa [abs_of_pos hρ_pos] using hρ_lt_r
        have hsum_ρ := (hr.hasSum_sub hmem_ρ).summable
        have ht0 : Filter.Tendsto (fun n : ℕ => ‖p n (fun _ => 1)‖ * ρ ^ n) Filter.atTop (nhds 0) := by
          have h := hsum_ρ.tendsto_cofinite_zero.norm
          rw [Nat.cofinite_eq_atTop, norm_zero] at h
          refine h.congr fun n => ?_
          have h1 : (fun _ : Fin n => z0 + (ρ : ℂ) - z0) = fun _ : Fin n => (ρ : ℂ) • (1 : ℂ) := by ext _; simp
          rw [h1, (p n).map_smul_univ]; simp [smul_eq_mul, abs_of_pos hρ_pos, mul_comm]
        obtain ⟨B, hB⟩ := (ht0.bddAbove_range)
        have hgeom : Summable (fun n : ℕ => max B 1 * ((1 / 2 : ℝ) ^ n)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        refine hgeom.of_nonneg_of_le (fun n => by positivity) fun n => ?_
        have hBn : ‖p n (fun _ => 1)‖ * ρ ^ n ≤ max B 1 :=
          le_trans (hB ⟨n, rfl⟩) (le_max_left B 1)
        have hpow : ρ2 ^ n = ρ ^ n * (1 / 2 : ℝ) ^ n := by
          dsimp [ρ2]; rw [div_eq_mul_inv, mul_pow]; norm_num
        rw [hpow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hBn (by positivity)
      set C : ℝ := ∑' k : ℕ, ‖p (m + 1 + k) (fun _ => 1)‖ * ρ2 ^ k
      have hG_cont : ContinuousAt G z0 := (hG_diff.continuousOn.continuousAt (hU.mem_nhds hz0))
      have hlim_G : Filter.Tendsto (fun t : ℝ => (t : ℂ) * G (z0 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Filter.Tendsto (fun t : ℝ => G (z0 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G z0)) := by
          have hc : Filter.Tendsto (fun t : ℝ => z0 + (t : ℂ)) (nhds 0) (nhds z0) := by
            have h := (show Continuous (fun t : ℝ => z0 + (t : ℂ)) by fun_prop).continuousAt (x := (0 : ℝ))
            simpa using h.tendsto
          exact (hG_cont.tendsto.comp hc).mono_left nhdsWithin_le_nhds
        simpa using h1.mul h2
      have hlim_P : Filter.Tendsto (fun t : ℝ => (t : ℂ) * G (z0 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (p m (fun _ => 1))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hbound_small : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ t < ρ2 ∧ t * C < ε := by
          have h1 : Set.Ioo (0 : ℝ) (min ρ2 (ε / (C + 1))) ∈ nhdsWithin 0 (Set.Ioi 0) :=
            Ioo_mem_nhdsGT (lt_min hρ2_pos (by
              have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
              positivity))
          filter_upwards [h1] with t ht
          have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
          have htρ : t < ρ2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
          have htε : t < ε / (C + 1) := lt_of_lt_of_le ht.2 (min_le_right _ _)
          have htC : t * C < ε := by
            have hlt : t * (C + 1) < ε := (lt_div_iff₀ (by linarith)).mp htε
            nlinarith [ht.1]
          exact ⟨ht.1, htρ, htC⟩
        filter_upwards [hbound_small] with t ⟨ht0, htρ, htC⟩
        have hzU : z0 + (t : ℂ) ∈ U := hδU (by
          rw [Metric.mem_ball, Complex.dist_eq]; simp [abs_of_pos ht0]; linarith)
        have hzeb : z0 + (t : ℂ) ∈ Metric.eball z0 r := by
          rw [Metric.mem_eball, edist_dist, Complex.dist_eq]
          simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hρ2_pos).mpr htρ) hρ2_lt_r
        have hsum_f := hr.hasSum_sub hzeb
        have hterm_eq : ∀ n : ℕ, p n (fun _ => z0 + (t : ℂ) - z0) = p n (fun _ => 1) * (t : ℂ) ^ n := fun n => by
          have h1 : (fun _ : Fin n => z0 + (t : ℂ) - z0) = fun _ : Fin n => (t : ℂ) • (1 : ℂ) := by ext _; simp
          rw [h1, (p n).map_smul_univ]; simp [smul_eq_mul, mul_comm]
        simp_rw [hterm_eq] at hsum_f
        have hf_eq : f (z0 + (t : ℂ)) = (t : ℂ) ^ (m + 1) * G (z0 + (t : ℂ)) := by
          simpa using hG_eq (z0 + (t : ℂ)) hzU
        have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
        have hdiv : (t : ℂ) * G (z0 + (t : ℂ)) =
            p m (fun _ => 1) + (t : ℂ) * ∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k := by
          have hshift := (hasSum_nat_add_iff' (m + 1)).mpr hsum_f
          have hfirst : ∑ i ∈ Finset.range (m + 1), p i (fun _ => 1) * (t : ℂ) ^ i =
              p m (fun _ => 1) * (t : ℂ) ^ m := by
            rw [Finset.sum_eq_single m]
            · intro i hi him
              have hlt : i < m := by simp only [Finset.mem_range] at hi; omega
              simp [hm_lt i hlt]
            · intro hm_not; exfalso; apply hm_not; simp
          rw [hfirst] at hshift
          have htsum_eq : ∑' k : ℕ, p (k + (m + 1)) (fun _ => 1) * (t : ℂ) ^ (k + (m + 1)) =
              f (z0 + (t : ℂ)) - p m (fun _ => 1) * (t : ℂ) ^ m := hshift.tsum_eq
          have hfac : ∑' k : ℕ, p (k + (m + 1)) (fun _ => 1) * (t : ℂ) ^ (k + (m + 1)) =
              (t : ℂ) ^ (m + 1) * ∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k := by
            rw [← tsum_mul_left]
            refine tsum_congr fun k => ?_
            rw [show k + (m + 1) = m + 1 + k by omega, pow_add]; ring
          rw [hfac, hf_eq] at htsum_eq
          have hm_ne_pow : (t : ℂ) ^ m ≠ 0 := pow_ne_zero m ht_ne
          apply mul_right_cancel₀ hm_ne_pow
          rw [pow_succ] at htsum_eq
          linear_combination -htsum_eq
        rw [Complex.dist_eq, hdiv, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        have hsumm_k : Summable (fun k : ℕ => ‖p (m + 1 + k) (fun _ => 1)‖ * ρ2 ^ k) := by
          have h1 := (summable_nat_add_iff (m + 1)).mpr hsumm_ρ2
          have h2 : Summable (fun k : ℕ => ‖p (k + (m + 1)) (fun _ => 1)‖ * ρ2 ^ (k + (m + 1)) / ρ2 ^ (m + 1)) :=
            h1.div_const (ρ2 ^ (m + 1))
          refine h2.congr fun k => ?_
          rw [show k + (m + 1) = m + 1 + k by omega, pow_add]
          field_simp [(pow_pos hρ2_pos (m + 1)).ne']
        have htsum_le : ‖∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k‖ ≤ C := by
          have hle1 : ‖∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k‖ ≤
              ∑' k : ℕ, ‖p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k‖ :=
            norm_tsum_le_tsum_norm (hsumm_k.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ.le k) (norm_nonneg _))
          refine le_trans hle1 (Summable.tsum_le_tsum ?_ ?_ hsumm_k)
          · intro k
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ.le k) (norm_nonneg _)
          · exact hsumm_k.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ.le k) (norm_nonneg _)
        nlinarith [ht0]
      exact hm_ne (tendsto_nhds_unique hlim_P hlim_G)
    apply hnot
    filter_upwards [Metric.eball_mem_nhds z0 hr.r_pos] with z hz
    have hsum := hr.hasSum_sub hz
    have h0 : (fun n => p n (fun _ => z - z0)) = 0 := funext fun n => by
      have h1 : (fun _ : Fin n => (z - z0) • (1 : ℂ)) = (fun _ : Fin n => z - z0) := by ext _; simp
      rw [← h1, (p n).map_smul_univ]; simp [hcoeff n]
    rw [h0] at hsum
    exact hsum.unique hasSum_zero
  classical
  set m := Nat.find hex_deriv
  have hzero_m : ∀ j < m, iteratedDeriv j f z0 = 0 := fun j hj => by
    by_contra hne; exact Nat.find_min hex_deriv hj hne
  obtain ⟨g, hg_diff, hg_eq, hg_id⟩ := hind m f hf hzero_m
  have hgz0_ne : g z0 ≠ 0 := by
    intro hg0
    have hm_ne : iteratedDeriv m f z0 ≠ 0 := Nat.find_spec hex_deriv
    rw [hg_id, hg0, mul_zero] at hm_ne
    exact hm_ne rfl
  exact ⟨m, g, hg_diff, hgz0_ne, hg_eq⟩

theorem argument_principle_zero_free {U : Set ℂ} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbdry : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d,
      (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) → f z ≠ 0)
    (hwind : (rectIntegral (fun z => deriv f z / f z) a b c d).im = 0) :
    ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d, f z ≠ 0 := by
  set R : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d
  have hR_compact : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have han : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hnot_zero : ∀ z0 ∈ U, ¬ ∀ᶠ z in nhds z0, f z = 0 := by
    intro z0 hz0 h0
    have heq := han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
      hU_conn hz0 h0
    have hcorner : ((a : ℂ) + (c : ℂ) * I) ∈ R := by
      simp [R, Complex.mem_reProdIm, hab.le, hcd.le]
    exact hbdry _ hcorner (Or.inl (by simp)) (heq (hsub hcorner))
  set Z : Set ℂ := {z ∈ R | f z = 0}
  have hZ_fin : Z.Finite := by
    by_contra hinf
    have hclosed : IsClosed Z :=
      (hf.continuousOn.mono hsub).preimage_isClosed_of_isClosed hR_compact.isClosed isClosed_singleton
    have hcomp : IsCompact Z := hR_compact.of_isClosed_subset hclosed (fun z hz => hz.1)
    obtain ⟨z0, hz0_mem, hz0_acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hcomp Set.Subset.rfl
    rcases (han z0 (hsub hz0_mem.1)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact hnot_zero z0 (hsub hz0_mem.1) h0
    · rw [accPt_iff_frequently] at hz0_acc
      have hfreq : ∃ᶠ z in nhdsWithin z0 {z0}ᶜ, z ∈ Z :=
        frequently_nhdsWithin_iff.mpr (hz0_acc.mono fun y hy => ⟨hy.2, hy.1⟩)
      have hcontra := hfreq.and_eventually hne
      obtain ⟨z, hzZ, hzne⟩ := hcontra.exists
      exact hzne hzZ.2
  classical
  have hfactor : ∀ (S : Finset ℂ) (F : ℂ → ℂ),
      (∀ z ∈ S, z ∈ U) → DifferentiableOn ℂ F U →
      (∀ z0 ∈ U, ¬ ∀ᶠ z in nhds z0, F z = 0) →
      (∀ z ∈ S, F z = 0) →
      ∃ (m : ℂ → ℕ) (H : ℂ → ℂ),
        DifferentiableOn ℂ H U ∧
        (∀ z ∈ S, 1 ≤ m z) ∧
        (∀ z ∈ S, H z ≠ 0) ∧
        (∀ z ∈ U, F z = (∏ w ∈ S, (z - w) ^ m w) * H z) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro F _ hF _ _
      exact ⟨fun _ => 0, F, hF, by simp, by simp, fun z _ => by simp⟩
    | @insert w S hw_not ih =>
      intro F hSU hF hF_nz hF_zero
      have hwU : w ∈ U := hSU w (Finset.mem_insert_self w S)
      obtain ⟨mw, F1, hF1_diff, hF1_w, hF_eq⟩ := factor_zero_dslope hU hF hwU (hF_nz w hwU)
      have hmw_ge1 : 1 ≤ mw := by
        by_contra h0
        have hmw0 : mw = 0 := by omega
        have := hF_eq w hwU
        rw [hmw0, pow_zero, one_mul, hF_zero w (Finset.mem_insert_self w S)] at this
        exact hF1_w this.symm
      have hF1_nz : ∀ z0 ∈ U, ¬ ∀ᶠ z in nhds z0, F1 z = 0 := by
        intro z0 hz0 h0
        apply hF_nz z0 hz0
        filter_upwards [h0, hU.mem_nhds hz0] with z hz hzU
        rw [hF_eq z hzU, hz, mul_zero]
      have hF1_zeroS : ∀ z ∈ S, F1 z = 0 := by
        intro z hz
        have hzw : z ≠ w := fun h => hw_not (h ▸ hz)
        have hzU : z ∈ U := hSU z (Finset.mem_insert_of_mem hz)
        have h1 := hF_eq z hzU
        rw [hF_zero z (Finset.mem_insert_of_mem hz)] at h1
        exact mul_left_cancel₀ (pow_ne_zero mw (sub_ne_zero.mpr hzw)) (by simpa using h1.symm)
      obtain ⟨mS, H, hH_diff, hmS_ge1, hH_neS, hF1_prod⟩ :=
        ih F1 (fun z hz => hSU z (Finset.mem_insert_of_mem hz)) hF1_diff hF1_nz hF1_zeroS
      have hH_w : H w ≠ 0 := by
        intro h0
        have := hF1_prod w hwU
        rw [h0, mul_zero] at this
        exact hF1_w this
      refine ⟨fun x => if x = w then mw else mS x, H, hH_diff, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · simp [hmw_ge1]
        · have hzw : z ≠ w := fun h => hw_not (h ▸ hzS)
          simp [hzw, hmS_ge1 z hzS]
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact hH_w
        · exact hH_neS z hzS
      · intro z hzU
        rw [Finset.prod_insert hw_not]
        simp only [ite_true]
        have hprod : ∏ x ∈ S, (z - x) ^ (if x = w then mw else mS x) = ∏ x ∈ S, (z - x) ^ mS x := by
          refine Finset.prod_congr rfl fun x hx => ?_
          have hxw : x ≠ w := fun h => hw_not (h ▸ hx)
          simp [hxw]
        rw [hprod, hF_eq z hzU, hF1_prod z hzU]; ring
  set ZS : Finset ℂ := hZ_fin.toFinset
  obtain ⟨m, H, hH_diff, hm_ge1, hH_neZ, hf_fac⟩ := hfactor ZS f
    (fun z hz => hsub (hZ_fin.mem_toFinset.mp hz).1) hf hnot_zero
    (fun z hz => (hZ_fin.mem_toFinset.mp hz).2)
  have hH_neR : ∀ z ∈ R, H z ≠ 0 := by
    intro z hzR hH0
    have hfz0 : f z = 0 := by rw [hf_fac z (hsub hzR), hH0, mul_zero]
    exact hH_neZ z (hZ_fin.mem_toFinset.mpr ⟨hzR, hfz0⟩) hH0
  have hlog_deriv : ∀ z ∈ R, (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) →
      deriv f z / f z = (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z := by
    intro z hzR hzb
    have hzU : z ∈ U := hsub hzR
    have hfz_ne : f z ≠ 0 := hbdry z hzR hzb
    have hHz_ne : H z ≠ 0 := hH_neR z hzR
    have hprod_ne : (∏ w ∈ ZS, (z - w) ^ m w) ≠ 0 := by
      intro h0; apply hfz_ne; rw [hf_fac z hzU, h0, zero_mul]
    have hzw_ne : ∀ w ∈ ZS, z - w ≠ 0 := fun w hw h0 => by
      have hzw : z = w := sub_eq_zero.mp h0
      rw [hzw] at hfz_ne
      exact hfz_ne (hZ_fin.mem_toFinset.mp hw).2
    have hderiv_prod : HasDerivAt (fun x : ℂ => ∏ w ∈ ZS, (x - w) ^ m w)
        ((∏ w ∈ ZS, (z - w) ^ m w) * ∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) z := by
      have hd_each : ∀ w ∈ ZS, HasDerivAt (fun x : ℂ => (x - w) ^ m w)
          ((m w : ℂ) * (z - w) ^ (m w - 1)) z := fun w _ => by
        have h : HasDerivAt (fun x : ℂ => (x - w) ^ m w) ((m w : ℂ) * (z - w) ^ (m w - 1) * 1) z :=
          ((hasDerivAt_id z).sub_const w).fun_pow (m w)
        simpa only [mul_one] using h
      have hdp := HasDerivAt.finsetProd hd_each
      have hfun_eq : (∏ w ∈ ZS, fun x : ℂ => (x - w) ^ m w) = fun x : ℂ => ∏ w ∈ ZS, (x - w) ^ m w := by
        ext x; simp [Finset.prod_apply]
      rw [hfun_eq] at hdp
      have hval : ∑ w ∈ ZS, (∏ u ∈ ZS.erase w, (z - u) ^ m u) • ((m w : ℂ) * (z - w) ^ (m w - 1)) =
          (∏ w ∈ ZS, (z - w) ^ m w) * ∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hsplit : ∏ u ∈ ZS, (z - u) ^ m u = (z - w) ^ m w * ∏ u ∈ ZS.erase w, (z - u) ^ m u :=
          (Finset.mul_prod_erase ZS (fun u => (z - u) ^ m u) hw).symm
        rw [hsplit, smul_eq_mul]
        have hmw : 1 ≤ m w := hm_ge1 w hw
        have hne := hzw_ne w hw
        have hpow : (z - w) ^ m w * (z - w)⁻¹ = (z - w) ^ (m w - 1) := by
          conv_lhs => rw [show m w = (m w - 1) + 1 by omega, pow_succ]
          field_simp [hne]
        calc (∏ u ∈ ZS.erase w, (z - u) ^ m u) * ((m w : ℂ) * (z - w) ^ (m w - 1))
            = (∏ u ∈ ZS.erase w, (z - u) ^ m u) * ((m w : ℂ) * ((z - w) ^ m w * (z - w)⁻¹)) := by rw [hpow]
          _ = _ := by ring
      rwa [hval] at hdp
    have hHd : HasDerivAt H (deriv H z) z := (hH_diff.differentiableAt (hU.mem_nhds hzU)).hasDerivAt
    have hfd : HasDerivAt f (((∏ w ∈ ZS, (z - w) ^ m w) * ∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) * H z +
        (∏ w ∈ ZS, (z - w) ^ m w) * deriv H z) z := by
      have hmul := hderiv_prod.mul hHd
      exact hmul.congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds hzU] with x hx; exact hf_fac x hx)
    rw [hfd.deriv, hf_fac z hzU]
    field_simp [hprod_ne, hHz_ne]
  have hrect_eq : rectIntegral (fun z => deriv f z / f z) a b c d =
      rectIntegral (fun z => (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z) a b c d := by
    unfold rectIntegral
    have hcb : ∀ x ∈ Set.uIcc a b,
        deriv f ((x : ℂ) + (c : ℂ) * I) / f ((x : ℂ) + (c : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) +
          deriv H ((x : ℂ) + (c : ℂ) * I) / H ((x : ℂ) + (c : ℂ) * I) := fun x hx => by
      rw [Set.uIcc_of_le hab.le] at hx
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hx, hcd.le]) (Or.inr (Or.inr (Or.inl (by simp))))
    have hct : ∀ x ∈ Set.uIcc a b,
        deriv f ((x : ℂ) + (d : ℂ) * I) / f ((x : ℂ) + (d : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) +
          deriv H ((x : ℂ) + (d : ℂ) * I) / H ((x : ℂ) + (d : ℂ) * I) := fun x hx => by
      rw [Set.uIcc_of_le hab.le] at hx
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hx, hcd.le]) (Or.inr (Or.inr (Or.inr (by simp))))
    have hcr : ∀ y ∈ Set.uIcc c d,
        deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) +
          deriv H ((b : ℂ) + (y : ℂ) * I) / H ((b : ℂ) + (y : ℂ) * I) := fun y hy => by
      rw [Set.uIcc_of_le hcd.le] at hy
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hab.le, hy]) (Or.inr (Or.inl (by simp)))
    have hcl : ∀ y ∈ Set.uIcc c d,
        deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) +
          deriv H ((a : ℂ) + (y : ℂ) * I) / H ((a : ℂ) + (y : ℂ) * I) := fun y hy => by
      rw [Set.uIcc_of_le hcd.le] at hy
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hab.le, hy]) (Or.inl (by simp))
    rw [intervalIntegral.integral_congr hcb, intervalIntegral.integral_congr hct,
        intervalIntegral.integral_congr hcr, intervalIntegral.integral_congr hcl]
  have hH_zero : rectIntegral (fun z => deriv H z / H z) a b c d = 0 := by
    refine rectIntegral_eq_zero_of_differentiableOn fun z hz => ?_
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le] at hz
    have hHd : DifferentiableOn ℂ (deriv H) U := hH_diff.deriv hU
    exact ((hHd.differentiableAt (hU.mem_nhds (hsub hz))).div
      (hH_diff.differentiableAt (hU.mem_nhds (hsub hz))) (hH_neR z hz)).differentiableWithinAt
  have hw_int : ∀ w ∈ ZS, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d := by
    intro w hw
    have hwR := (hZ_fin.mem_toFinset.mp hw).1
    have hfw0 := (hZ_fin.mem_toFinset.mp hw).2
    have h1 := hwR.1; have h2 := hwR.2
    refine ⟨lt_of_le_of_ne h1.1 (fun h => hbdry w hwR (Or.inl h.symm) hfw0),
            lt_of_le_of_ne h1.2 (fun h => hbdry w hwR (Or.inr (Or.inl h)) hfw0),
            lt_of_le_of_ne h2.1 (fun h => hbdry w hwR (Or.inr (Or.inr (Or.inl h.symm))) hfw0),
            lt_of_le_of_ne h2.2 (fun h => hbdry w hwR (Or.inr (Or.inr (Or.inr h))) hfw0)⟩
  have hrect_sum : rectIntegral (fun z => (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z) a b c d =
      2 * (Real.pi : ℂ) * I * ∑ w ∈ ZS, (m w : ℂ) := by
    have hH_cont : ContinuousOn (fun z => deriv H z / H z) (Set.uIcc a b ×ℂ Set.uIcc c d) := by
      refine ContinuousOn.div ?_ (hH_diff.continuousOn.mono ?_) ?_
      · exact ((hH_diff.deriv hU).continuousOn).mono (by rwa [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le])
      · rwa [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
      · intro z hz; rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le] at hz; exact hH_neR z hz
    have hhint : ∀ y : ℝ, (y = c ∨ y = d) →
        ∀ w ∈ ZS, IntervalIntegrable (fun x : ℝ => (m w : ℂ) * (((x : ℂ) + (y : ℂ) * I) - w)⁻¹) volume a b := by
      intro y hy w hw
      obtain ⟨_, _, hc, hd⟩ := hw_int w hw
      refine ContinuousOn.intervalIntegrable fun x _ => ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_)
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    have hvint : ∀ x : ℝ, (x = a ∨ x = b) →
        ∀ w ∈ ZS, IntervalIntegrable (fun y : ℝ => (m w : ℂ) * (((x : ℂ) + (y : ℂ) * I) - w)⁻¹) volume c d := by
      intro x hx w hw
      obtain ⟨ha, hb, _, _⟩ := hw_int w hw
      refine ContinuousOn.intervalIntegrable fun y _ => ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_)
      have := congrArg Complex.re h0; simp at this; rcases hx with rfl | rfl <;> linarith
    have hH_hb : IntervalIntegrable (fun x : ℝ => deriv H ((x : ℂ) + (c : ℂ) * I) / H ((x : ℂ) + (c : ℂ) * I)) volume a b :=
      (hH_cont.comp (by fun_prop) (fun x hx => by simp [Complex.mem_reProdIm, hx, Set.left_mem_uIcc])).intervalIntegrable
    have hH_ht : IntervalIntegrable (fun x : ℝ => deriv H ((x : ℂ) + (d : ℂ) * I) / H ((x : ℂ) + (d : ℂ) * I)) volume a b :=
      (hH_cont.comp (by fun_prop) (fun x hx => by simp [Complex.mem_reProdIm, hx, Set.right_mem_uIcc])).intervalIntegrable
    have hH_vr : IntervalIntegrable (fun y : ℝ => deriv H ((b : ℂ) + (y : ℂ) * I) / H ((b : ℂ) + (y : ℂ) * I)) volume c d :=
      (hH_cont.comp (by fun_prop) (fun y hy => by simp [Complex.mem_reProdIm, Set.right_mem_uIcc, hy])).intervalIntegrable
    have hH_vl : IntervalIntegrable (fun y : ℝ => deriv H ((a : ℂ) + (y : ℂ) * I) / H ((a : ℂ) + (y : ℂ) * I)) volume c d :=
      (hH_cont.comp (by fun_prop) (fun y hy => by simp [Complex.mem_reProdIm, Set.left_mem_uIcc, hy])).intervalIntegrable
    have hsplit_all : rectIntegral (fun z => (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z) a b c d =
        (∑ w ∈ ZS, (m w : ℂ) * rectIntegral (fun z => (z - w)⁻¹) a b c d) +
          rectIntegral (fun z => deriv H z / H z) a b c d := by
      have hs_hb : IntervalIntegrable (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) volume a b := by
        have hfun : (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun x : ℝ => (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) := by ext x; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hhint c (Or.inl rfl) w hw)
      have hs_ht : IntervalIntegrable (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) volume a b := by
        have hfun : (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun x : ℝ => (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) := by ext x; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hhint d (Or.inr rfl) w hw)
      have hs_vr : IntervalIntegrable (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) volume c d := by
        have hfun : (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun y : ℝ => (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) := by ext y; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hvint b (Or.inr rfl) w hw)
      have hs_vl : IntervalIntegrable (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) volume c d := by
        have hfun : (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun y : ℝ => (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) := by ext y; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hvint a (Or.inl rfl) w hw)
      unfold rectIntegral
      rw [intervalIntegral.integral_add hs_hb hH_hb,
          intervalIntegral.integral_add hs_ht hH_ht,
          intervalIntegral.integral_add hs_vr hH_vr,
          intervalIntegral.integral_add hs_vl hH_vl,
          intervalIntegral.integral_finsetSum (fun w hw => hhint c (Or.inl rfl) w hw),
          intervalIntegral.integral_finsetSum (fun w hw => hhint d (Or.inr rfl) w hw),
          intervalIntegral.integral_finsetSum (fun w hw => hvint b (Or.inr rfl) w hw),
          intervalIntegral.integral_finsetSum (fun w hw => hvint a (Or.inl rfl) w hw)]
      simp only [intervalIntegral.integral_const_mul]
      have hcomm : ∀ w ∈ ZS,
          ((m w : ℂ) * ∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) -
          ((m w : ℂ) * ∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) +
          I * ((m w : ℂ) * ∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) -
          I * ((m w : ℂ) * ∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) =
          (m w : ℂ) * ((((∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) -
            (∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) - w)⁻¹)) +
            I * (∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) - w)⁻¹)) -
            I * (∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) - w)⁻¹)) := fun w _ => by ring
      rw [← Finset.sum_congr rfl hcomm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hsplit_all, hH_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hw_int w hw
    rw [rectIntegral_inv_sub h1 h2 h3 h4]; ring
  rw [hrect_eq, hrect_sum] at hwind
  have him : (2 * (Real.pi : ℂ) * I * ∑ w ∈ ZS, (m w : ℂ)).im =
      2 * Real.pi * ((∑ w ∈ ZS, m w : ℕ) : ℝ) := by
    have hcast : (∑ w ∈ ZS, (m w : ℂ)) = (((∑ w ∈ ZS, m w : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    simp [Complex.mul_im, Complex.mul_re]
  rw [him] at hwind
  have hsum_zero : ∑ w ∈ ZS, m w = 0 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have hR0 : ((∑ w ∈ ZS, m w : ℕ) : ℝ) = 0 := by nlinarith
    exact_mod_cast hR0
  intro z hzR hfz0
  have hzZ : z ∈ ZS := hZ_fin.mem_toFinset.mpr ⟨hzR, hfz0⟩
  have hle : m z ≤ ∑ w ∈ ZS, m w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hzZ
  have hge := hm_ge1 z hzZ
  omega

-- ## 3. Eight-direction sector winding certification with conjugate symmetry
end B5Step4C


theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H2_R1.H4 := by
  dsimp only [OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H2_R1.H4]
  refine ⟨fun N => B5Step4A.psi_le_cheb N,
    fun N hN => B5Step4A.psi5_sub_theta5_le N hN,
    fun l c a hl hc ha => by simpa [B5Step4A.wGauss] using B5Step4A.wGauss_mellin_eq hl hc ha,
    fun l α x hl hα0 hα1 hx hz M => by
      simpa [B5Step4A.wGauss] using B5Step4A.sum_vonMangoldt_wGauss_tail_le hl hα0 hα1 hx hz M,
    fun a b c d z0 h1 h2 h3 h4 => by
      simpa [B5Step4C.rectIntegral] using B5Step4C.rectIntegral_inv_sub h1 h2 h3 h4⟩
