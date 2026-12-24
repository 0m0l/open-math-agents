-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2608_16086_R1

open OMA.S_arxiv_2608_16086
open PowerSeries

namespace OMA.Proof_arxiv_2608_16086_R1_H1

noncomputable section

private abbrev QSeries := PowerSeries ℤ
private abbrev BiSeries := PowerSeries QSeries
private abbrev qVar : QSeries := PowerSeries.X
private abbrev xVar : BiSeries := PowerSeries.X

/-! ### Section 1: Formal power series helpers -/

private lemma geometric_mul_one_sub_qVar_pow {i : ℕ} (hi : 0 < i) :
    geometric i * (1 - qVar ^ i) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [geometric, PowerSeries.coeff_mk]
  by_cases hle : i ≤ n
  · rw [if_pos hle, if_neg (by omega : n ≠ 0)]
    have hdvd : i ∣ n ↔ i ∣ n - i := by
      constructor
      · intro h
        exact (Nat.dvd_sub_iff_left hle dvd_rfl).mpr h
      · intro h
        have hsum : n = (n - i) + i := (Nat.sub_add_cancel hle).symm
        rw [hsum]
        exact dvd_add h dvd_rfl
    by_cases h : i ∣ n
    · rw [if_pos h, if_pos (hdvd.mp h), sub_self]
    · rw [if_neg h, if_neg (mt hdvd.mpr h), sub_self]
  · rw [if_neg hle, sub_zero]
    have hlt : n < i := Nat.lt_of_not_ge hle
    by_cases h0 : n = 0
    · subst h0
      simp
    · rw [if_neg h0, if_neg]
      intro hdvd
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd) hle

private lemma one_sub_qVar_pow_mul_geometric {i : ℕ} (hi : 0 < i) :
    (1 - qVar ^ i) * geometric i = 1 := by
  rw [mul_comm, geometric_mul_one_sub_qVar_pow hi]

private lemma pochhammer_mul_invPochhammer (m : ℕ) :
    pochhammer m * invPochhammer m = 1 := by
  simp only [pochhammer, invPochhammer, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  exact one_sub_qVar_pow_mul_geometric (Nat.succ_pos i)

private lemma invPochhammer_mul_pochhammer (m : ℕ) :
    invPochhammer m * pochhammer m = 1 := by
  rw [mul_comm, pochhammer_mul_invPochhammer]

private lemma pochhammer_succ (m : ℕ) :
    pochhammer (m + 1) = pochhammer m * (1 - qVar ^ (m + 1)) :=
  Finset.prod_range_succ _ m

private lemma invPochhammer_succ (m : ℕ) :
    invPochhammer (m + 1) = invPochhammer m * geometric (m + 1) :=
  Finset.prod_range_succ _ m

private lemma one_sub_qVar_pow_mul_invPochhammer_succ (m : ℕ) :
    (1 - qVar ^ (m + 1)) * invPochhammer (m + 1) = invPochhammer m := by
  rw [invPochhammer_succ, mul_left_comm, one_sub_qVar_pow_mul_geometric (Nat.succ_pos m), mul_one]

private lemma eq_zero_of_one_sub_qVar_pow_mul_eq_zero {d : ℕ} (hd : 0 < d) {f : QSeries}
    (h : (1 - qVar ^ d) * f = 0) : f = 0 := by
  have h1 := congrArg (geometric d * ·) h
  rw [mul_zero, ← mul_assoc, geometric_mul_one_sub_qVar_pow hd, one_mul] at h1
  exact h1

private lemma coeff_mul_eq_of_coeff_le {f g : QSeries} {N : ℕ}
    (h : ∀ n ≤ N, PowerSeries.coeff n f = PowerSeries.coeff n g) (p : QSeries) :
    ∀ n ≤ N, PowerSeries.coeff n (p * f) = PowerSeries.coeff n (p * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx2 : x.2 ≤ N := le_trans (le_of_add_le_right (Finset.HasAntidiagonal.mem_antidiagonal.mp hx).le) hn
  rw [h x.2 hx2]

private lemma coeff_mul_one_sub_qVar_pow_of_lt {f : QSeries} {N d : ℕ} (hd : N < d) :
    ∀ n ≤ N, PowerSeries.coeff n (f * (1 - qVar ^ d)) = PowerSeries.coeff n f := by
  intro n hn
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (by omega), sub_zero]

private lemma coeff_prod_one_sub_qVar_pow_of_gt {α : Type*} [DecidableEq α]
    (s : Finset α) (e : α → ℕ) {N : ℕ} (he : ∀ a ∈ s, N < e a) :
    ∀ n ≤ N, PowerSeries.coeff n (∏ a ∈ s, (1 - qVar ^ e a)) = PowerSeries.coeff n 1 := by
  induction s using Finset.induction_on with
  | empty => intro n _; simp
  | insert a s ha ih =>
      intro n hn
      rw [Finset.prod_insert ha, mul_comm]
      rw [coeff_mul_one_sub_qVar_pow_of_lt (he a (Finset.mem_insert_self a s)) n hn]
      exact ih (fun b hb => he b (Finset.mem_insert_of_mem hb)) n hn

private lemma coeff_qVar_pow_mul_of_lt {f : QSeries} {a n : ℕ} (h : n < a) :
    PowerSeries.coeff n (qVar ^ a * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

/-! ### Section 2: Symmetric finite q-binomial identity and Jacobi Triple Product -/

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  unfold tri
  have heven : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  have h1 := two_mul_tri n
  have h2 := two_mul_tri (n + 1)
  linarith

private def qPoch (M n : ℕ) : QSeries :=
  ∏ i ∈ Finset.range n, (1 - qVar ^ (M * (i + 1)))

private def invQPoch (M n : ℕ) : QSeries :=
  ∏ i ∈ Finset.range n, geometric (M * (i + 1))

private lemma qPoch_zero (M : ℕ) : qPoch M 0 = 1 := by simp [qPoch]

private lemma qPoch_succ (M n : ℕ) :
    qPoch M (n + 1) = qPoch M n * (1 - qVar ^ (M * (n + 1))) :=
  Finset.prod_range_succ _ n

private lemma qPoch_mul_invQPoch {M : ℕ} (hM : 0 < M) (n : ℕ) :
    qPoch M n * invQPoch M n = 1 := by
  simp only [qPoch, invQPoch, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  exact one_sub_qVar_pow_mul_geometric (Nat.mul_pos hM (Nat.succ_pos i))

private lemma qPoch_eq_mul_prod_Ico {M a b : ℕ} (hab : a ≤ b) :
    qPoch M b = qPoch M a * ∏ j ∈ Finset.Ico a b, (1 - qVar ^ (M * (j + 1))) := by
  simp only [qPoch]
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  exact (Finset.prod_Ico_consecutive _ (Nat.zero_le a) hab).symm

private def qBinom {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => qBinom q n (r + 1) + q ^ (n - r) * qBinom q n r

private lemma qBinom_eq_zero_of_lt {R : Type*} [CommRing R] (q : R) :
    ∀ n r : ℕ, n < r → qBinom q n r = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, r + 1, h => by
      have h1 : n < r := by omega
      have h2 : n < r + 1 := by omega
      simp [qBinom, qBinom_eq_zero_of_lt q n (r + 1) h2, qBinom_eq_zero_of_lt q n r h1]

private lemma qBinom_self {R : Type*} [CommRing R] (q : R) :
    ∀ n : ℕ, qBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
      simp [qBinom, qBinom_eq_zero_of_lt q n (n + 1) (Nat.lt_succ_self n), qBinom_self q n]

private lemma qBinom_mul_qPoch {M : ℕ} :
    ∀ (n r : ℕ), r ≤ n → qBinom (qVar ^ M) n r * qPoch M r * qPoch M (n - r) = qPoch M n
  | 0, r, hr => by
      have hr0 : r = 0 := by omega
      subst hr0
      simp [qBinom, qPoch]
  | n + 1, 0, _ => by simp [qBinom, qPoch_zero]
  | n + 1, r + 1, hr => by
      by_cases hre : r = n
      · subst hre
        simp [qBinom_self, qPoch_zero]
      · have hrn : r < n := by omega
        have h1 := qBinom_mul_qPoch (M := M) n (r + 1) (by omega)
        have h2 := qBinom_mul_qPoch (M := M) n r (by omega)
        have hsub1 : n + 1 - (r + 1) = n - r := by omega
        have hsub2 : n - r = (n - (r + 1)) + 1 := by omega
        rw [qBinom, hsub1, add_mul, add_mul]
        have hterm1 :
            qBinom (qVar ^ M) n (r + 1) * qPoch M (r + 1) * qPoch M (n - r) =
              qPoch M n * (1 - qVar ^ (M * (n - r))) := by
          have hqstep : qPoch M (n - r) = qPoch M (n - (r + 1)) * (1 - qVar ^ (M * (n - r))) := by
            conv_lhs => rw [hsub2, qPoch_succ]
            rw [← hsub2]
          rw [hqstep]
          calc
            qBinom (qVar ^ M) n (r + 1) * qPoch M (r + 1) *
                (qPoch M (n - (r + 1)) * (1 - qVar ^ (M * (n - r))))
                = (qBinom (qVar ^ M) n (r + 1) * qPoch M (r + 1) * qPoch M (n - (r + 1))) *
                    (1 - qVar ^ (M * (n - r))) := by ring
            _ = qPoch M n * (1 - qVar ^ (M * (n - r))) := by rw [h1]
        have hterm2 :
            (qVar ^ M) ^ (n - r) * qBinom (qVar ^ M) n r * qPoch M (r + 1) * qPoch M (n - r) =
              qPoch M n * (qVar ^ (M * (n - r)) * (1 - qVar ^ (M * (r + 1)))) := by
          rw [qPoch_succ M r, ← pow_mul]
          calc
            qVar ^ (M * (n - r)) * qBinom (qVar ^ M) n r *
                (qPoch M r * (1 - qVar ^ (M * (r + 1)))) * qPoch M (n - r)
                = (qBinom (qVar ^ M) n r * qPoch M r * qPoch M (n - r)) *
                    (qVar ^ (M * (n - r)) * (1 - qVar ^ (M * (r + 1)))) := by ring
            _ = qPoch M n * (qVar ^ (M * (n - r)) * (1 - qVar ^ (M * (r + 1)))) := by rw [h2]
        rw [hterm1, hterm2, qPoch_succ]
        have hexp : M * (n - r) + M * (r + 1) = M * (n + 1) := by
          rw [← mul_add]
          congr 1
          omega
        calc
          qPoch M n * (1 - qVar ^ (M * (n - r))) +
              qPoch M n * (qVar ^ (M * (n - r)) * (1 - qVar ^ (M * (r + 1))))
              = qPoch M n * (1 - qVar ^ (M * (n - r)) * qVar ^ (M * (r + 1))) := by ring
          _ = qPoch M n * (1 - qVar ^ (M * (n + 1))) := by rw [← pow_add, hexp]

private lemma qBinom_pascal2 {M : ℕ} (hM : 0 < M) (n r : ℕ) :
    qBinom (qVar ^ M) (n + 1) (r + 1) =
      (qVar ^ M) ^ (r + 1) * qBinom (qVar ^ M) n (r + 1) + qBinom (qVar ^ M) n r := by
  by_cases hlt : n < r
  · rw [qBinom_eq_zero_of_lt _ (n + 1) (r + 1) (by omega),
      qBinom_eq_zero_of_lt _ n (r + 1) (by omega), qBinom_eq_zero_of_lt _ n r hlt]
    ring
  · by_cases hre : r = n
    · subst hre
      rw [qBinom_self, qBinom_eq_zero_of_lt _ r (r + 1) (Nat.lt_succ_self r), qBinom_self]
      ring
    · have hrn : r < n := by omega
      have hmul :
          qBinom (qVar ^ M) (n + 1) (r + 1) * (qPoch M (r + 1) * qPoch M (n - r)) =
            ((qVar ^ M) ^ (r + 1) * qBinom (qVar ^ M) n (r + 1) + qBinom (qVar ^ M) n r) *
              (qPoch M (r + 1) * qPoch M (n - r)) := by
        have h0 := qBinom_mul_qPoch (M := M) (n + 1) (r + 1) (by omega)
        have h1 := qBinom_mul_qPoch (M := M) n (r + 1) (by omega)
        have h2 := qBinom_mul_qPoch (M := M) n r (by omega)
        have hsub1 : n + 1 - (r + 1) = n - r := by omega
        have hsub2 : n - r = (n - (r + 1)) + 1 := by omega
        rw [hsub1] at h0
        rw [← mul_assoc, h0, add_mul]
        have ht1 :
            (qVar ^ M) ^ (r + 1) * qBinom (qVar ^ M) n (r + 1) *
                (qPoch M (r + 1) * qPoch M (n - r)) =
              qPoch M n * (qVar ^ (M * (r + 1)) * (1 - qVar ^ (M * (n - r)))) := by
          have hqstep : qPoch M (n - r) = qPoch M (n - (r + 1)) * (1 - qVar ^ (M * (n - r))) := by
            conv_lhs => rw [hsub2, qPoch_succ]
            rw [← hsub2]
          rw [← pow_mul, hqstep]
          calc
            qVar ^ (M * (r + 1)) * qBinom (qVar ^ M) n (r + 1) *
                (qPoch M (r + 1) * (qPoch M (n - (r + 1)) * (1 - qVar ^ (M * (n - r)))))
                = (qBinom (qVar ^ M) n (r + 1) * qPoch M (r + 1) * qPoch M (n - (r + 1))) *
                    (qVar ^ (M * (r + 1)) * (1 - qVar ^ (M * (n - r)))) := by ring
            _ = qPoch M n * (qVar ^ (M * (r + 1)) * (1 - qVar ^ (M * (n - r)))) := by rw [h1]
        have ht2 :
            qBinom (qVar ^ M) n r * (qPoch M (r + 1) * qPoch M (n - r)) =
              qPoch M n * (1 - qVar ^ (M * (r + 1))) := by
          rw [qPoch_succ M r]
          calc
            qBinom (qVar ^ M) n r * (qPoch M r * (1 - qVar ^ (M * (r + 1))) * qPoch M (n - r))
                = (qBinom (qVar ^ M) n r * qPoch M r * qPoch M (n - r)) *
                    (1 - qVar ^ (M * (r + 1))) := by ring
            _ = qPoch M n * (1 - qVar ^ (M * (r + 1))) := by rw [h2]
        rw [ht1, ht2, qPoch_succ]
        have hexp : M * (r + 1) + M * (n - r) = M * (n + 1) := by
          rw [← mul_add]
          congr 1
          omega
        calc
          qPoch M n * (1 - qVar ^ (M * (n + 1)))
              = qPoch M n * (1 - qVar ^ (M * (r + 1)) * qVar ^ (M * (n - r))) := by
                  rw [← pow_add, hexp]
          _ = qPoch M n * (qVar ^ (M * (r + 1)) * (1 - qVar ^ (M * (n - r)))) +
                qPoch M n * (1 - qVar ^ (M * (r + 1))) := by ring
      have hinv := congrArg (· * (invQPoch M (r + 1) * invQPoch M (n - r))) hmul
      have hunit : (qPoch M (r + 1) * qPoch M (n - r)) *
          (invQPoch M (r + 1) * invQPoch M (n - r)) = 1 := by
        calc
          (qPoch M (r + 1) * qPoch M (n - r)) * (invQPoch M (r + 1) * invQPoch M (n - r))
              = (qPoch M (r + 1) * invQPoch M (r + 1)) * (qPoch M (n - r) * invQPoch M (n - r)) := by
                  ring
          _ = 1 * 1 := by rw [qPoch_mul_invQPoch hM, qPoch_mul_invQPoch hM]
          _ = 1 := mul_one 1
      simpa only [mul_assoc, hunit, mul_one] using hinv

private def qBinomZ (q : QSeries) (N : ℕ) (m : ℤ) : QSeries :=
  if -(N : ℤ) ≤ m ∧ m ≤ (N : ℤ) then qBinom q (2 * N) ((N : ℤ) + m).toNat else 0

private lemma qBinomZ_zero (q : QSeries) : qBinomZ q 0 0 = 1 := by
  simp [qBinomZ, qBinom]

private lemma qBinomZ_two_step {M : ℕ} (hM : 0 < M) (N : ℕ) (m : ℤ)
    (hm1 : -((N + 1 : ℕ) : ℤ) ≤ m) (hm2 : m ≤ ((N + 1 : ℕ) : ℤ)) :
    qBinomZ (qVar ^ M) (N + 1) m =
      (1 + (qVar ^ M) ^ (2 * N + 1)) * qBinomZ (qVar ^ M) N m +
        (qVar ^ M) ^ ((N + 1 : ℤ) - m).toNat * qBinomZ (qVar ^ M) N (m - 1) +
        (qVar ^ M) ^ ((N + 1 : ℤ) + m).toNat * qBinomZ (qVar ^ M) N (m + 1) := by
  have hL : qBinomZ (qVar ^ M) (N + 1) m =
      qBinom (qVar ^ M) (2 * N + 2) (((N + 1 : ℕ) : ℤ) + m).toNat := by
    rw [qBinomZ, if_pos ⟨hm1, hm2⟩, show 2 * (N + 1) = 2 * N + 2 by omega]
  rw [hL]
  by_cases hneg : m = -((N + 1 : ℕ) : ℤ)
  · subst hneg
    have h0 : (((N + 1 : ℕ) : ℤ) + -((N + 1 : ℕ) : ℤ)).toNat = 0 := by omega
    have h1 : ¬ (-(N : ℤ) ≤ -((N + 1 : ℕ) : ℤ) ∧ -((N + 1 : ℕ) : ℤ) ≤ (N : ℤ)) := by omega
    have h2 : ¬ (-(N : ℤ) ≤ -((N + 1 : ℕ) : ℤ) - 1 ∧ -((N + 1 : ℕ) : ℤ) - 1 ≤ (N : ℤ)) := by omega
    have h3 : -(N : ℤ) ≤ -((N + 1 : ℕ) : ℤ) + 1 ∧ -((N + 1 : ℕ) : ℤ) + 1 ≤ (N : ℤ) := by omega
    have h4 : ((N : ℤ) + (-((N + 1 : ℕ) : ℤ) + 1)).toNat = 0 := by omega
    have h5 : ((N + 1 : ℤ) + -((N + 1 : ℕ) : ℤ)).toNat = 0 := by omega
    rw [qBinomZ, if_neg h1, qBinomZ, if_neg h2, qBinomZ, if_pos h3, h0, h4, h5]
    simp [qBinom]
  · by_cases hpos : m = ((N + 1 : ℕ) : ℤ)
    · subst hpos
      have h0 : (((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ)).toNat = 2 * N + 2 := by omega
      have h1 : ¬ (-(N : ℤ) ≤ ((N + 1 : ℕ) : ℤ) ∧ ((N + 1 : ℕ) : ℤ) ≤ (N : ℤ)) := by omega
      have h2 : -(N : ℤ) ≤ ((N + 1 : ℕ) : ℤ) - 1 ∧ ((N + 1 : ℕ) : ℤ) - 1 ≤ (N : ℤ) := by omega
      have h3 : ¬ (-(N : ℤ) ≤ ((N + 1 : ℕ) : ℤ) + 1 ∧ ((N + 1 : ℕ) : ℤ) + 1 ≤ (N : ℤ)) := by omega
      have h4 : ((N : ℤ) + (((N + 1 : ℕ) : ℤ) - 1)).toNat = 2 * N := by omega
      have h5 : ((N + 1 : ℤ) - ((N + 1 : ℕ) : ℤ)).toNat = 0 := by omega
      rw [qBinomZ, if_neg h1, qBinomZ, if_pos h2, qBinomZ, if_neg h3, h0, h4, h5]
      simp [qBinom_self]
    · have hm_in : -(N : ℤ) ≤ m ∧ m ≤ (N : ℤ) := by omega
      set r := ((N : ℤ) + m).toNat with hr_def
      have hr_le : r ≤ 2 * N := by omega
      have hidx : (((N + 1 : ℕ) : ℤ) + m).toNat = r + 1 := by omega
      have hexp1 : ((N + 1 : ℤ) - m).toNat = 2 * N + 1 - r := by omega
      have hexp2 : ((N + 1 : ℤ) + m).toNat = r + 1 := by omega
      rw [hidx, hexp1, hexp2]
      have hqmid : qBinomZ (qVar ^ M) N m = qBinom (qVar ^ M) (2 * N) r := by
        rw [qBinomZ, if_pos hm_in]
      have hqleft : qBinomZ (qVar ^ M) N (m - 1) =
          if r = 0 then 0 else qBinom (qVar ^ M) (2 * N) (r - 1) := by
        by_cases hr0 : r = 0
        · have hout : ¬ (-(N : ℤ) ≤ m - 1 ∧ m - 1 ≤ (N : ℤ)) := by omega
          rw [if_pos hr0, qBinomZ, if_neg hout]
        · have hin : -(N : ℤ) ≤ m - 1 ∧ m - 1 ≤ (N : ℤ) := by omega
          have hto : ((N : ℤ) + (m - 1)).toNat = r - 1 := by omega
          rw [if_neg hr0, qBinomZ, if_pos hin, hto]
      have hqright : qBinomZ (qVar ^ M) N (m + 1) = qBinom (qVar ^ M) (2 * N) (r + 1) := by
        by_cases hr2N : r = 2 * N
        · have hout : ¬ (-(N : ℤ) ≤ m + 1 ∧ m + 1 ≤ (N : ℤ)) := by omega
          rw [qBinomZ, if_neg hout, hr2N, qBinom_eq_zero_of_lt _ (2 * N) (2 * N + 1) (Nat.lt_succ_self _)]
        · have hin : -(N : ℤ) ≤ m + 1 ∧ m + 1 ≤ (N : ℤ) := by omega
          have hto : ((N : ℤ) + (m + 1)).toNat = r + 1 := by omega
          rw [qBinomZ, if_pos hin, hto]
      rw [hqmid, hqleft, hqright]
      rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega, qBinom]
      rw [show (2 * N + 1) - r = 2 * N + 1 - r by rfl]
      rw [qBinom_pascal2 hM (2 * N) r]
      by_cases hr0 : r = 0
      · rw [hr0]
        simp [qBinom]
        ring
      · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have hs' : r = s + 1 := hs
        rw [hs', if_neg (Nat.succ_ne_zero s), Nat.add_sub_cancel]
        rw [qBinom_pascal2 hM (2 * N) s]
        have hpow : (qVar ^ M) ^ (2 * N + 1 - (s + 1)) * (qVar ^ M) ^ (s + 1) =
            (qVar ^ M) ^ (2 * N + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          (qVar ^ M) ^ (s + 1 + 1) * qBinom (qVar ^ M) (2 * N) (s + 1 + 1) +
              qBinom (qVar ^ M) (2 * N) (s + 1) +
              (qVar ^ M) ^ (2 * N + 1 - (s + 1)) *
                ((qVar ^ M) ^ (s + 1) * qBinom (qVar ^ M) (2 * N) (s + 1) +
                  qBinom (qVar ^ M) (2 * N) s)
              = (1 + (qVar ^ M) ^ (2 * N + 1 - (s + 1)) * (qVar ^ M) ^ (s + 1)) *
                  qBinom (qVar ^ M) (2 * N) (s + 1) +
                (qVar ^ M) ^ (2 * N + 1 - (s + 1)) * qBinom (qVar ^ M) (2 * N) s +
                (qVar ^ M) ^ (s + 1 + 1) * qBinom (qVar ^ M) (2 * N) (s + 1 + 1) := by ring
          _ = (1 + (qVar ^ M) ^ (2 * N + 1)) * qBinom (qVar ^ M) (2 * N) (s + 1) +
                (qVar ^ M) ^ (2 * N + 1 - (s + 1)) * qBinom (qVar ^ M) (2 * N) s +
                (qVar ^ M) ^ (s + 1 + 1) * qBinom (qVar ^ M) (2 * N) (s + 1 + 1) := by rw [hpow]

private def jtpExp (M i : ℕ) (m : ℤ) : ℕ :=
  ((M : ℤ) * m * (m + 1) / 2 - (i : ℤ) * m).toNat

private lemma jtpExp_int_eq {M i : ℕ} (hi1 : 0 < i) (hiM : i < M) (m : ℤ) :
    (jtpExp M i m : ℤ) = (M : ℤ) * m * (m + 1) / 2 - (i : ℤ) * m := by
  unfold jtpExp
  have hnonneg : 0 ≤ (M : ℤ) * m * (m + 1) / 2 - (i : ℤ) * m := by
    have heven : 2 ∣ m * (m + 1) := Int.even_mul_succ_self m |>.two_dvd
    obtain ⟨t, ht⟩ := heven
    have hmul : (M : ℤ) * m * (m + 1) / 2 = (M : ℤ) * t := by
      have : (M : ℤ) * m * (m + 1) = 2 * ((M : ℤ) * t) := by
        calc
          (M : ℤ) * m * (m + 1) = (M : ℤ) * (m * (m + 1)) := by ring
          _ = (M : ℤ) * (2 * t) := by rw [ht]
          _ = 2 * ((M : ℤ) * t) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hmul]
    have hiMz : (i : ℤ) + 1 ≤ (M : ℤ) := by omega
    have hi1z : (1 : ℤ) ≤ (i : ℤ) := by omega
    rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
    · have hm1 : m + 1 ≤ 0 := by omega
      have ht0 : 0 ≤ t := by nlinarith
      nlinarith
    · have ht0 : t = 0 := by omega
      rw [ht0]; simp
    · have hmt : m ≤ t := by nlinarith
      nlinarith
  exact Int.toNat_of_nonneg hnonneg

private lemma jtpExp_ofNat {M i : ℕ} (hi1 : 0 < i) (hiM : i < M) (n : ℕ) :
    jtpExp M i (n : ℤ) = M * tri n - i * n := by
  have h1 := jtpExp_int_eq hi1 hiM (n : ℤ)
  have h2 : (M : ℤ) * (n : ℤ) * ((n : ℤ) + 1) / 2 = ((M * tri n : ℕ) : ℤ) := by
    have ht := two_mul_tri n
    have : (M : ℤ) * (n : ℤ) * ((n : ℤ) + 1) = 2 * ((M * tri n : ℕ) : ℤ) := by
      push_cast
      have htz : (2 : ℤ) * (tri n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast ht
      nlinarith
    rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  have hle : i * n ≤ M * tri n := by
    cases n with
    | zero => simp
    | succ n =>
        have ht := two_mul_tri (n + 1)
        have hnt : n + 1 ≤ tri (n + 1) := by
          have h1 : 2 * (n + 1) ≤ (n + 1) * (n + 2) := by
            rw [mul_comm 2]
            exact Nat.mul_le_mul_left (n + 1) (by omega)
          have ht' : 2 * tri (n + 1) = (n + 1) * (n + 2) := ht
          omega
        exact Nat.mul_le_mul hiM.le hnt
  have hz : (jtpExp M i (n : ℤ) : ℤ) = ((M * tri n - i * n : ℕ) : ℤ) := by
    rw [h1, h2, Nat.cast_sub hle]
    push_cast
    ring
  exact Int.ofNat.inj hz

private lemma jtpExp_neg_succ {M i : ℕ} (hi1 : 0 < i) (hiM : i < M) (n : ℕ) :
    jtpExp M i (-((n + 1 : ℕ) : ℤ)) = M * tri n + i * (n + 1) := by
  have h1 := jtpExp_int_eq hi1 hiM (-((n + 1 : ℕ) : ℤ))
  have h2 : (M : ℤ) * (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) + 1) / 2 =
      ((M * tri n : ℕ) : ℤ) := by
    have ht := two_mul_tri n
    have : (M : ℤ) * (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) + 1) =
        2 * ((M * tri n : ℕ) : ℤ) := by
      push_cast
      have htz : (2 : ℤ) * (tri n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast ht
      nlinarith
    rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  have hz : (jtpExp M i (-((n + 1 : ℕ) : ℤ)) : ℤ) = ((M * tri n + i * (n + 1) : ℕ) : ℤ) := by
    rw [h1, h2]
    push_cast
    ring
  exact Int.ofNat.inj hz

private lemma jtpExp_shift_sub {M i : ℕ} (hi1 : 0 < i) (hiM : i < M) (N : ℕ) (m : ℤ)
    (hm : m ≤ (N + 1 : ℤ)) :
    jtpExp M i (m - 1) + (M * N + (M - i)) = jtpExp M i m + M * ((N + 1 : ℤ) - m).toNat := by
  have h1 := jtpExp_int_eq hi1 hiM (m - 1)
  have h2 := jtpExp_int_eq hi1 hiM m
  have h3 : (((N + 1 : ℤ) - m).toNat : ℤ) = (N + 1 : ℤ) - m := Int.toNat_of_nonneg (by omega)
  have hdiv : (M : ℤ) * (m - 1) * ((m - 1) + 1) / 2 + (M : ℤ) * m =
      (M : ℤ) * m * (m + 1) / 2 := by
    have heven : 2 ∣ (m - 1) * m := by
      simpa [sub_add_cancel] using (Int.even_mul_succ_self (m - 1)).two_dvd
    obtain ⟨t, ht⟩ := heven
    have hL : (M : ℤ) * (m - 1) * ((m - 1) + 1) / 2 = (M : ℤ) * t := by
      have : (M : ℤ) * (m - 1) * ((m - 1) + 1) = 2 * ((M : ℤ) * t) := by
        calc
          (M : ℤ) * (m - 1) * ((m - 1) + 1) = (M : ℤ) * ((m - 1) * m) := by ring
          _ = (M : ℤ) * (2 * t) := by rw [ht]
          _ = 2 * ((M : ℤ) * t) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
    have hR : (M : ℤ) * m * (m + 1) / 2 = (M : ℤ) * t + (M : ℤ) * m := by
      have : (M : ℤ) * m * (m + 1) = 2 * ((M : ℤ) * t + (M : ℤ) * m) := by
        have hstep : m * (m + 1) = (m - 1) * m + 2 * m := by ring
        calc
          (M : ℤ) * m * (m + 1) = (M : ℤ) * ((m - 1) * m + 2 * m) := by rw [← hstep]; ring
          _ = (M : ℤ) * (2 * t + 2 * m) := by rw [ht]
          _ = 2 * ((M : ℤ) * t + (M : ℤ) * m) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hL, hR]
  have hz : ((jtpExp M i (m - 1) + (M * N + (M - i)) : ℕ) : ℤ) =
      ((jtpExp M i m + M * ((N + 1 : ℤ) - m).toNat : ℕ) : ℤ) := by
    push_cast
    rw [h1, h2, h3, Nat.cast_sub hiM.le]
    linarith
  exact Int.ofNat.inj hz

private lemma jtpExp_shift_add {M i : ℕ} (hi1 : 0 < i) (hiM : i < M) (N : ℕ) (m : ℤ)
    (hm : -((N + 1 : ℕ) : ℤ) ≤ m) :
    jtpExp M i (m + 1) + (M * N + i) = jtpExp M i m + M * ((N + 1 : ℤ) + m).toNat := by
  have h1 := jtpExp_int_eq hi1 hiM (m + 1)
  have h2 := jtpExp_int_eq hi1 hiM m
  have h3 : (((N + 1 : ℤ) + m).toNat : ℤ) = (N + 1 : ℤ) + m := Int.toNat_of_nonneg (by omega)
  have hdiv : (M : ℤ) * (m + 1) * ((m + 1) + 1) / 2 =
      (M : ℤ) * m * (m + 1) / 2 + (M : ℤ) * (m + 1) := by
    have heven : 2 ∣ m * (m + 1) := (Int.even_mul_succ_self m).two_dvd
    obtain ⟨t, ht⟩ := heven
    have hR : (M : ℤ) * m * (m + 1) / 2 = (M : ℤ) * t := by
      have : (M : ℤ) * m * (m + 1) = 2 * ((M : ℤ) * t) := by
        calc
          (M : ℤ) * m * (m + 1) = (M : ℤ) * (m * (m + 1)) := by ring
          _ = (M : ℤ) * (2 * t) := by rw [ht]
          _ = 2 * ((M : ℤ) * t) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
    have hL : (M : ℤ) * (m + 1) * ((m + 1) + 1) / 2 = (M : ℤ) * t + (M : ℤ) * (m + 1) := by
      have : (M : ℤ) * (m + 1) * ((m + 1) + 1) = 2 * ((M : ℤ) * t + (M : ℤ) * (m + 1)) := by
        have hstep : (m + 1) * ((m + 1) + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        calc
          (M : ℤ) * (m + 1) * ((m + 1) + 1) = (M : ℤ) * (m * (m + 1) + 2 * (m + 1)) := by
            rw [← hstep]; ring
          _ = (M : ℤ) * (2 * t + 2 * (m + 1)) := by rw [ht]
          _ = 2 * ((M : ℤ) * t + (M : ℤ) * (m + 1)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hL, hR]
  have hz : ((jtpExp M i (m + 1) + (M * N + i) : ℕ) : ℤ) =
      ((jtpExp M i m + M * ((N + 1 : ℤ) + m).toNat : ℕ) : ℤ) := by
    push_cast
    rw [h1, h2, h3]
    linarith
  exact Int.ofNat.inj hz

private lemma neg_one_pow_natAbs_sub_one (m : ℤ) :
    -((-1 : QSeries) ^ (m - 1).natAbs) = (-1 : QSeries) ^ m.natAbs := by
  have hpar : (m - 1).natAbs % 2 ≠ m.natAbs % 2 := by omega
  rcases Nat.even_or_odd m.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hodd : Odd (m - 1).natAbs := Nat.odd_iff.mpr (by omega)
    rw [hk, Even.neg_one_pow ⟨k, rfl⟩, hodd.neg_one_pow, neg_neg]
  · have heven : Even (m - 1).natAbs := Nat.even_iff.mpr (by omega)
    rw [hk, Odd.neg_one_pow ⟨k, rfl⟩, heven.neg_one_pow]

private lemma neg_one_pow_natAbs_add_one (m : ℤ) :
    -((-1 : QSeries) ^ (m + 1).natAbs) = (-1 : QSeries) ^ m.natAbs := by
  have h := neg_one_pow_natAbs_sub_one (m + 1)
  rw [add_sub_cancel_right] at h
  rw [← h, neg_neg]

private lemma finite_jtp_identity {M i : ℕ} (hi1 : 0 < i) (hiM : i < M) :
    ∀ N : ℕ,
      ∏ t ∈ Finset.range N, (1 - qVar ^ (M * t + i)) * (1 - qVar ^ (M * (t + 1) - i)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m
  | 0 => by simp [qBinomZ_zero, jtpExp]
  | N + 1 => by
      have hM : 0 < M := lt_trans hi1 hiM
      rw [Finset.prod_range_succ, finite_jtp_identity hi1 hiM N]
      have hsubM : M * (N + 1) - i = M * N + (M - i) := by
        rw [Nat.mul_add, mul_one]
        omega
      rw [hsubM]
      have hfac :
          (1 - qVar ^ (M * N + i)) * (1 - qVar ^ (M * N + (M - i))) =
            (1 + (qVar ^ M) ^ (2 * N + 1)) - qVar ^ (M * N + i) - qVar ^ (M * N + (M - i)) := by
        have hexp : (M * N + i) + (M * N + (M - i)) = M * (2 * N + 1) := by
          have : i + (M - i) = M := Nat.add_sub_of_le hiM.le
          linarith
        calc
          (1 - qVar ^ (M * N + i)) * (1 - qVar ^ (M * N + (M - i)))
              = 1 + qVar ^ (M * N + i) * qVar ^ (M * N + (M - i)) -
                  qVar ^ (M * N + i) - qVar ^ (M * N + (M - i)) := by ring
          _ = 1 + qVar ^ (M * (2 * N + 1)) - qVar ^ (M * N + i) -
                  qVar ^ (M * N + (M - i)) := by rw [← pow_add, hexp]
          _ = (1 + (qVar ^ M) ^ (2 * N + 1)) - qVar ^ (M * N + i) -
                  qVar ^ (M * N + (M - i)) := by rw [← pow_mul]
      rw [hfac, mul_sub, mul_sub]
      set S0 := Finset.Icc (-(N : ℤ)) (N : ℤ)
      set S1 := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
      have hsub01 : S0 ⊆ S1 := by
        intro x hx
        simp only [S0, S1, Finset.mem_Icc] at hx ⊢
        omega
      have hsum1 :
          (∑ m ∈ S0, (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) *
              (1 + (qVar ^ M) ^ (2 * N + 1)) =
            ∑ m ∈ S1, (-1 : QSeries) ^ m.natAbs *
              ((1 + (qVar ^ M) ^ (2 * N + 1)) * qBinomZ (qVar ^ M) N m) * qVar ^ jtpExp M i m := by
        rw [Finset.sum_mul]
        refine Finset.sum_subset hsub01 ?_ |>.trans (Finset.sum_congr rfl fun m _ => by ring)
        intro m _ hm0
        have hout : ¬ (-(N : ℤ) ≤ m ∧ m ≤ (N : ℤ)) := by
          simpa [S0, Finset.mem_Icc] using hm0
        simp [qBinomZ, hout]
      have hsum2 :
          -((∑ m ∈ S0, (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) *
              qVar ^ (M * N + i)) =
            ∑ m ∈ S1, (-1 : QSeries) ^ m.natAbs *
              ((qVar ^ M) ^ ((N + 1 : ℤ) + m).toNat * qBinomZ (qVar ^ M) N (m + 1)) *
              qVar ^ jtpExp M i m := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        have himg_sub : S0.image (fun x : ℤ => x - 1) ⊆ S1 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          simp only [S0, S1, Finset.mem_Icc] at hx ⊢
          omega
        have hstep1 :
            ∑ m ∈ S0, -((-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m *
                qVar ^ jtpExp M i m * qVar ^ (M * N + i)) =
              ∑ m ∈ S0.image (fun x : ℤ => x - 1),
                -((-1 : QSeries) ^ (m + 1).natAbs * qBinomZ (qVar ^ M) N (m + 1) *
                  qVar ^ jtpExp M i (m + 1) * qVar ^ (M * N + i)) := by
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
          refine Finset.sum_congr rfl fun m _ => by simp
        rw [hstep1]
        refine (Finset.sum_subset himg_sub ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
        · intro m _ hm_not
          have hout : ¬ (-(N : ℤ) ≤ m + 1 ∧ m + 1 ≤ (N : ℤ)) := by
            intro h
            exact hm_not (Finset.mem_image.mpr ⟨m + 1, by simpa [S0, Finset.mem_Icc] using h, by omega⟩)
          rw [qBinomZ, if_neg hout]
          ring
        · simp only [S1, Finset.mem_Icc] at hm
          rw [mul_assoc _ (qVar ^ jtpExp M i (m + 1)), ← pow_add,
            jtpExp_shift_add hi1 hiM N m hm.1, pow_add, pow_mul]
          calc
            -((-1 : QSeries) ^ (m + 1).natAbs * qBinomZ (qVar ^ M) N (m + 1) *
                (qVar ^ jtpExp M i m * (qVar ^ M) ^ ((N + 1 : ℤ) + m).toNat))
                = (-((-1 : QSeries) ^ (m + 1).natAbs)) *
                    ((qVar ^ M) ^ ((N + 1 : ℤ) + m).toNat * qBinomZ (qVar ^ M) N (m + 1)) *
                    qVar ^ jtpExp M i m := by ring
            _ = (-1 : QSeries) ^ m.natAbs *
                    ((qVar ^ M) ^ ((N + 1 : ℤ) + m).toNat * qBinomZ (qVar ^ M) N (m + 1)) *
                    qVar ^ jtpExp M i m := by rw [neg_one_pow_natAbs_add_one]
      have hsum3 :
          -((∑ m ∈ S0, (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) *
              qVar ^ (M * N + (M - i))) =
            ∑ m ∈ S1, (-1 : QSeries) ^ m.natAbs *
              ((qVar ^ M) ^ ((N + 1 : ℤ) - m).toNat * qBinomZ (qVar ^ M) N (m - 1)) *
              qVar ^ jtpExp M i m := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        have himg_sub : S0.image (fun x : ℤ => x + 1) ⊆ S1 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          simp only [S0, S1, Finset.mem_Icc] at hx ⊢
          omega
        have hstep1 :
            ∑ m ∈ S0, -((-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m *
                qVar ^ jtpExp M i m * qVar ^ (M * N + (M - i))) =
              ∑ m ∈ S0.image (fun x : ℤ => x + 1),
                -((-1 : QSeries) ^ (m - 1).natAbs * qBinomZ (qVar ^ M) N (m - 1) *
                  qVar ^ jtpExp M i (m - 1) * qVar ^ (M * N + (M - i))) := by
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
          refine Finset.sum_congr rfl fun m _ => by simp
        rw [hstep1]
        refine (Finset.sum_subset himg_sub ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
        · intro m _ hm_not
          have hout : ¬ (-(N : ℤ) ≤ m - 1 ∧ m - 1 ≤ (N : ℤ)) := by
            intro h
            exact hm_not (Finset.mem_image.mpr ⟨m - 1, by simpa [S0, Finset.mem_Icc] using h, by omega⟩)
          rw [qBinomZ, if_neg hout]
          ring
        · simp only [S1, Finset.mem_Icc] at hm
          rw [mul_assoc _ (qVar ^ jtpExp M i (m - 1)), ← pow_add,
            jtpExp_shift_sub hi1 hiM N m (by omega), pow_add, pow_mul]
          calc
            -((-1 : QSeries) ^ (m - 1).natAbs * qBinomZ (qVar ^ M) N (m - 1) *
                (qVar ^ jtpExp M i m * (qVar ^ M) ^ ((N + 1 : ℤ) - m).toNat))
                = (-((-1 : QSeries) ^ (m - 1).natAbs)) *
                    ((qVar ^ M) ^ ((N + 1 : ℤ) - m).toNat * qBinomZ (qVar ^ M) N (m - 1)) *
                    qVar ^ jtpExp M i m := by ring
            _ = (-1 : QSeries) ^ m.natAbs *
                    ((qVar ^ M) ^ ((N + 1 : ℤ) - m).toNat * qBinomZ (qVar ^ M) N (m - 1)) *
                    qVar ^ jtpExp M i m := by rw [neg_one_pow_natAbs_sub_one]
      have hcomb :
          (∑ m ∈ S0, (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) *
              (1 + (qVar ^ M) ^ (2 * N + 1)) -
            (∑ m ∈ S0, (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) *
              qVar ^ (M * N + i) -
            (∑ m ∈ S0, (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) *
              qVar ^ (M * N + (M - i)) =
          (∑ m ∈ S0, (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) *
              (1 + (qVar ^ M) ^ (2 * N + 1)) +
            -((∑ m ∈ S0, (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) *
              qVar ^ (M * N + i)) +
            -((∑ m ∈ S0, (-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) *
              qVar ^ (M * N + (M - i))) := by ring
      rw [hcomb, hsum1, hsum2, hsum3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [S1, Finset.mem_Icc] at hm
      rw [qBinomZ_two_step hM N m hm.1 hm.2]
      ring

private lemma qPoch_mul_qBinomZ_eq_prod {M : ℕ} (hM : 0 < M) (N : ℕ) (m : ℤ)
    (hm1 : -(N : ℤ) ≤ m) (hm2 : m ≤ (N : ℤ)) :
    qPoch M N * qBinomZ (qVar ^ M) N m =
      (∏ j ∈ Finset.Ico (N - m.natAbs) N, (1 - qVar ^ (M * (j + 1)))) *
        (∏ j ∈ Finset.Ico (N + m.natAbs) (2 * N), (1 - qVar ^ (M * (j + 1)))) := by
  have hmabs : m.natAbs ≤ N := by omega
  have hdef : qBinomZ (qVar ^ M) N m = qBinom (qVar ^ M) (2 * N) ((N : ℤ) + m).toNat := by
    simp [qBinomZ, hm1, hm2]
  rw [hdef]
  set r := ((N : ℤ) + m).toNat
  have hr_le : r ≤ 2 * N := by omega
  have hmul :
      qPoch M N * qBinom (qVar ^ M) (2 * N) r * (qPoch M r * qPoch M (2 * N - r)) =
        ((∏ j ∈ Finset.Ico (N - m.natAbs) N, (1 - qVar ^ (M * (j + 1)))) *
          (∏ j ∈ Finset.Ico (N + m.natAbs) (2 * N), (1 - qVar ^ (M * (j + 1))))) *
          (qPoch M r * qPoch M (2 * N - r)) := by
    have hqb := qBinom_mul_qPoch (M := M) (2 * N) r hr_le
    have hL : qPoch M N * qBinom (qVar ^ M) (2 * N) r * (qPoch M r * qPoch M (2 * N - r)) =
        qPoch M N * qPoch M (2 * N) := by
      calc
        qPoch M N * qBinom (qVar ^ M) (2 * N) r * (qPoch M r * qPoch M (2 * N - r))
            = qPoch M N * (qBinom (qVar ^ M) (2 * N) r * qPoch M r * qPoch M (2 * N - r)) := by ring
        _ = qPoch M N * qPoch M (2 * N) := by rw [hqb]
    rw [hL]
    have hpair : (r = N + m.natAbs ∧ 2 * N - r = N - m.natAbs) ∨
        (r = N - m.natAbs ∧ 2 * N - r = N + m.natAbs) := by omega
    have h1 := qPoch_eq_mul_prod_Ico (M := M) (a := N - m.natAbs) (b := N) (by omega)
    have h2 := qPoch_eq_mul_prod_Ico (M := M) (a := N + m.natAbs) (b := 2 * N) (by omega)
    rcases hpair with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · rw [hr2, hr1, h1, h2]
      ring
    · rw [hr2, hr1, h1, h2]
      ring
  have hinv := congrArg (· * (invQPoch M r * invQPoch M (2 * N - r))) hmul
  have hunit : (qPoch M r * qPoch M (2 * N - r)) *
      (invQPoch M r * invQPoch M (2 * N - r)) = 1 := by
    calc
      (qPoch M r * qPoch M (2 * N - r)) * (invQPoch M r * invQPoch M (2 * N - r))
          = (qPoch M r * invQPoch M r) * (qPoch M (2 * N - r) * invQPoch M (2 * N - r)) := by ring
      _ = 1 * 1 := by rw [qPoch_mul_invQPoch hM, qPoch_mul_invQPoch hM]
      _ = 1 := mul_one 1
  simpa only [mul_assoc, hunit, mul_one] using hinv

private lemma jtp_error_bound {M i : ℕ} (hi1 : 0 < i) (hiM : i < M) (N : ℕ) (m : ℤ)
    (hm1 : -(N : ℤ) ≤ m) (hm2 : m ≤ (N : ℤ)) :
    N < jtpExp M i m + M * (N - m.natAbs + 1) := by
  have hM2 : 2 ≤ M := by omega
  have heq := jtpExp_int_eq hi1 hiM m
  have hsub : ((N - m.natAbs + 1 : ℕ) : ℤ) = (N : ℤ) - (m.natAbs : ℤ) + 1 := by omega
  suffices h : (N : ℤ) < (jtpExp M i m : ℤ) + (M : ℤ) * ((N - m.natAbs + 1 : ℕ) : ℤ) by
    exact_mod_cast h
  rw [heq, hsub]
  have heven : 2 ∣ m * (m + 1) := (Int.even_mul_succ_self m).two_dvd
  obtain ⟨t, ht⟩ := heven
  have hmul : (M : ℤ) * m * (m + 1) / 2 = (M : ℤ) * t := by
    have : (M : ℤ) * m * (m + 1) = 2 * ((M : ℤ) * t) := by
      calc
        (M : ℤ) * m * (m + 1) = (M : ℤ) * (m * (m + 1)) := by ring
        _ = (M : ℤ) * (2 * t) := by rw [ht]
        _ = 2 * ((M : ℤ) * t) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hmul]
  have hiMz : (i : ℤ) + 1 ≤ (M : ℤ) := by omega
  have hM2z : (2 : ℤ) ≤ (M : ℤ) := by omega
  have hi1z : (1 : ℤ) ≤ (i : ℤ) := by omega
  rcases le_or_gt 0 m with hm0 | hm0
  · have habs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0
    rw [habs]
    have hsq : 0 ≤ (m - 1) * (m - 2) := by
      by_cases hm_eq : m = 0
      · subst hm_eq; decide
      · by_cases hm_eq1 : m = 1
        · subst hm_eq1; decide
        · have : 2 ≤ m := by omega
          nlinarith
    nlinarith
  · have habs : (m.natAbs : ℤ) = -m := by omega
    rw [habs]
    have hsq : 0 ≤ (-m - 1) * (-m - 2) := by
      by_cases hm_eq : m = -1
      · subst hm_eq; decide
      · have : m ≤ -2 := by omega
        nlinarith
    nlinarith

private lemma jtp_coeff_eq_theta {M i : ℕ} (hi1 : 0 < i) (hiM : i < M) (N : ℕ) :
    ∀ n ≤ N,
      PowerSeries.coeff n
        (qPoch M N * ∏ t ∈ Finset.range N, (1 - qVar ^ (M * t + i)) * (1 - qVar ^ (M * (t + 1) - i))) =
      PowerSeries.coeff n
        (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : QSeries) ^ m.natAbs * qVar ^ jtpExp M i m) := by
  have hM : 0 < M := lt_trans hi1 hiM
  intro n hn
  rw [finite_jtp_identity hi1 hiM N, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_Icc] at hm
  have hrearr :
      qPoch M N * ((-1 : QSeries) ^ m.natAbs * qBinomZ (qVar ^ M) N m * qVar ^ jtpExp M i m) =
        ((-1 : QSeries) ^ m.natAbs * qVar ^ jtpExp M i m) *
          (qPoch M N * qBinomZ (qVar ^ M) N m) := by ring
  rw [hrearr, qPoch_mul_qBinomZ_eq_prod hM N m hm.1 hm.2]
  have hbound := jtp_error_bound hi1 hiM N m hm.1 hm.2
  have hprod_eq :
      ∀ d ≤ n - jtpExp M i m,
        PowerSeries.coeff d
          ((∏ j ∈ Finset.Ico (N - m.natAbs) N, (1 - qVar ^ (M * (j + 1)))) *
            (∏ j ∈ Finset.Ico (N + m.natAbs) (2 * N), (1 - qVar ^ (M * (j + 1))))) =
        PowerSeries.coeff d 1 := by
    intro d hd
    have hMpos : 1 ≤ M * (N - m.natAbs + 1) := Nat.mul_pos hM (Nat.succ_pos _)
    have hd_lt : d < M * (N - m.natAbs + 1) := by omega
    have h1 : ∀ k ≤ d, PowerSeries.coeff k
        (∏ j ∈ Finset.Ico (N - m.natAbs) N, (1 - qVar ^ (M * (j + 1)))) = PowerSeries.coeff k 1 := by
      refine coeff_prod_one_sub_qVar_pow_of_gt _ _ fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      have : M * (N - m.natAbs + 1) ≤ M * (j + 1) := Nat.mul_le_mul_left M (by omega)
      omega
    have h2 : ∀ k ≤ d, PowerSeries.coeff k
        (∏ j ∈ Finset.Ico (N + m.natAbs) (2 * N), (1 - qVar ^ (M * (j + 1)))) = PowerSeries.coeff k 1 := by
      refine coeff_prod_one_sub_qVar_pow_of_gt _ _ fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      have : M * (N - m.natAbs + 1) ≤ M * (j + 1) := Nat.mul_le_mul_left M (by omega)
      omega
    rw [coeff_mul_eq_of_coeff_le h2 _ d le_rfl, mul_one, h1 d le_rfl]
  by_cases hle : jtpExp M i m ≤ n
  · have hsign :
        ((-1 : QSeries) ^ m.natAbs * qVar ^ jtpExp M i m) *
          ((∏ j ∈ Finset.Ico (N - m.natAbs) N, (1 - qVar ^ (M * (j + 1)))) *
            (∏ j ∈ Finset.Ico (N + m.natAbs) (2 * N), (1 - qVar ^ (M * (j + 1))))) =
          qVar ^ jtpExp M i m *
            ((-1 : QSeries) ^ m.natAbs *
              ((∏ j ∈ Finset.Ico (N - m.natAbs) N, (1 - qVar ^ (M * (j + 1)))) *
                (∏ j ∈ Finset.Ico (N + m.natAbs) (2 * N), (1 - qVar ^ (M * (j + 1)))))) := by ring
    rw [hsign, PowerSeries.coeff_X_pow_mul', if_pos hle]
    rw [coeff_mul_eq_of_coeff_le hprod_eq _ (n - jtpExp M i m) le_rfl, mul_one]
    rw [mul_comm ((-1 : QSeries) ^ m.natAbs), PowerSeries.coeff_X_pow_mul', if_pos hle]
  · have hsign1 :
        ((-1 : QSeries) ^ m.natAbs * qVar ^ jtpExp M i m) *
          ((∏ j ∈ Finset.Ico (N - m.natAbs) N, (1 - qVar ^ (M * (j + 1)))) *
            (∏ j ∈ Finset.Ico (N + m.natAbs) (2 * N), (1 - qVar ^ (M * (j + 1))))) =
          qVar ^ jtpExp M i m *
            ((-1 : QSeries) ^ m.natAbs *
              ((∏ j ∈ Finset.Ico (N - m.natAbs) N, (1 - qVar ^ (M * (j + 1)))) *
                (∏ j ∈ Finset.Ico (N + m.natAbs) (2 * N), (1 - qVar ^ (M * (j + 1)))))) := by ring
    rw [hsign1, PowerSeries.coeff_X_pow_mul', if_neg hle]
    rw [mul_comm ((-1 : QSeries) ^ m.natAbs), PowerSeries.coeff_X_pow_mul', if_neg hle]

/-! ### Section 3: Bivariate formal power series infrastructure -/

private def scaleX (r : ℕ) : BiSeries →+* BiSeries :=
  PowerSeries.rescale (qVar ^ r)

private lemma coeff_scaleX (r d : ℕ) (F : BiSeries) :
    PowerSeries.coeff d (scaleX r F) = qVar ^ (r * d) * PowerSeries.coeff d F := by
  simp [scaleX, PowerSeries.coeff_rescale, pow_mul]

private lemma scaleX_zero (F : BiSeries) : scaleX 0 F = F := by
  simp [scaleX]

private lemma scaleX_comp (r s : ℕ) (F : BiSeries) :
    scaleX r (scaleX s F) = scaleX (r + s) F := by
  simp [scaleX, PowerSeries.rescale_rescale, ← pow_add, add_comm]

private lemma scaleX_C (r : ℕ) (f : QSeries) : scaleX r (C f) = C f := by
  ext d
  rw [coeff_scaleX, PowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

private lemma scaleX_xVar (r : ℕ) : scaleX r xVar = C (qVar ^ r) * xVar := by
  ext d
  rw [coeff_scaleX, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

private lemma scaleX_xVar_pow (r a : ℕ) :
    scaleX r (xVar ^ a) = C (qVar ^ (r * a)) * xVar ^ a := by
  rw [map_pow, scaleX_xVar, mul_pow, ← map_pow, ← pow_mul]

private def IsTriangular (F : BiSeries) : Prop :=
  ∀ d n : ℕ, n < d → PowerSeries.coeff n (PowerSeries.coeff d F) = 0

private lemma isTriangular_zero : IsTriangular 0 := by
  intro d n _; simp

private lemma isTriangular_one : IsTriangular 1 := by
  intro d n h
  rw [PowerSeries.coeff_one, if_neg (by omega), map_zero]

private lemma isTriangular_C (f : QSeries) : IsTriangular (C f) := by
  intro d n h
  rw [PowerSeries.coeff_C, if_neg (by omega), map_zero]

private lemma isTriangular_add {A B : BiSeries} (hA : IsTriangular A) (hB : IsTriangular B) :
    IsTriangular (A + B) := by
  intro d n h
  rw [map_add, map_add, hA d n h, hB d n h, add_zero]

private lemma isTriangular_sub {A B : BiSeries} (hA : IsTriangular A) (hB : IsTriangular B) :
    IsTriangular (A - B) := by
  intro d n h
  rw [map_sub, map_sub, hA d n h, hB d n h, sub_zero]

private lemma isTriangular_neg {A : BiSeries} (hA : IsTriangular A) : IsTriangular (-A) := by
  intro d n h
  rw [map_neg, map_neg, hA d n h, neg_zero]

private lemma isTriangular_mul {A B : BiSeries} (hA : IsTriangular A) (hB : IsTriangular B) :
    IsTriangular (A * B) := by
  intro d n h
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  by_cases h1 : q.1 < p.1
  · rw [hA p.1 q.1 h1, zero_mul]
  · have h2 : q.2 < p.2 := by omega
    rw [hB p.2 q.2 h2, mul_zero]

private lemma isTriangular_prod {α : Type*} (s : Finset α) (f : α → BiSeries)
    (hf : ∀ a ∈ s, IsTriangular (f a)) : IsTriangular (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTriangular_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isTriangular_mul (hf a (Finset.mem_insert_self a s))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma isTriangular_scaleX (r : ℕ) {F : BiSeries} (hF : IsTriangular F) :
    IsTriangular (scaleX r F) := by
  intro d n h
  rw [coeff_scaleX, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact hF d (n - r * d) (by omega)
  · rfl

private lemma isTriangular_C_qVar_pow_mul_xVar_pow {a b : ℕ} (h : b ≤ a) :
    IsTriangular (C (qVar ^ a) * xVar ^ b) := by
  intro d n hnd
  rw [PowerSeries.coeff_C_mul_X_pow]
  split_ifs with hdb
  · subst hdb
    rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
  · simp

private def eval1 (F : BiSeries) : QSeries :=
  PowerSeries.mk fun n => ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff d F)

private lemma coeff_eval1 (F : BiSeries) (n : ℕ) :
    PowerSeries.coeff n (eval1 F) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff d F) :=
  PowerSeries.coeff_mk n _

private lemma eval1_zero : eval1 0 = 0 := by
  ext n; simp [coeff_eval1]

private lemma eval1_one : eval1 1 = 1 := by
  ext n
  rw [coeff_eval1, PowerSeries.coeff_one]
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro d _ hd0
    simp [PowerSeries.coeff_one, hd0]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

private lemma eval1_C (f : QSeries) : eval1 (C f) = f := by
  ext n
  rw [coeff_eval1, Finset.sum_eq_single 0]
  · simp
  · intro d _ hd0
    simp [PowerSeries.coeff_C, hd0]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

private lemma eval1_add (A B : BiSeries) : eval1 (A + B) = eval1 A + eval1 B := by
  ext n
  simp only [coeff_eval1, map_add, Finset.sum_add_distrib]

private lemma eval1_sub (A B : BiSeries) : eval1 (A - B) = eval1 A - eval1 B := by
  ext n
  simp only [coeff_eval1, map_sub, Finset.sum_sub_distrib]

private lemma eval1_neg (A : BiSeries) : eval1 (-A) = -eval1 A := by
  ext n
  simp only [coeff_eval1, map_neg, Finset.sum_neg_distrib]

private lemma eval1_mul {A B : BiSeries} (hA : IsTriangular A) (hB : IsTriangular B) :
    eval1 (A * B) = eval1 A * eval1 B := by
  ext n
  rw [coeff_eval1, PowerSeries.coeff_mul]
  have hLHS :
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff d (A * B)) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ d ∈ Finset.range (n + 1),
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              PowerSeries.coeff q.1 (PowerSeries.coeff p.1 A) *
                PowerSeries.coeff q.2 (PowerSeries.coeff p.2 B) := by
    calc
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff d (A * B))
          = ∑ d ∈ Finset.range (n + 1),
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
                ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
                  PowerSeries.coeff q.1 (PowerSeries.coeff p.1 A) *
                    PowerSeries.coeff q.2 (PowerSeries.coeff p.2 B) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [PowerSeries.coeff_mul, map_sum]
            refine Finset.sum_congr rfl fun p _ => PowerSeries.coeff_mul n _ _
      _ = ∑ d ∈ Finset.range (n + 1),
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
                PowerSeries.coeff q.1 (PowerSeries.coeff p.1 A) *
                  PowerSeries.coeff q.2 (PowerSeries.coeff p.2 B) := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hLHS]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqn := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [coeff_eval1, coeff_eval1, Finset.sum_mul_sum]
  set f : ℕ × ℕ → ℤ := fun p =>
    PowerSeries.coeff q.1 (PowerSeries.coeff p.1 A) *
      PowerSeries.coeff q.2 (PowerSeries.coeff p.2 B)
  have h1 :
      ∑ d ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
          f p := by
    have hsigma :
        ∑ d ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p =
          ∑ x ∈ (Finset.range (n + 1)).sigma Finset.HasAntidiagonal.antidiagonal, f x.2 :=
      (Finset.sum_sigma (Finset.range (n + 1)) Finset.HasAntidiagonal.antidiagonal
        (fun x => f x.2)).symm
    rw [hsigma]
    refine Finset.sum_nbij' (fun x => x.2) (fun p => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hd, hp⟩
      rw [Finset.mem_range] at hd
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
      dsimp only
      omega
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      cases x
      simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact hp
    · intro p _; rfl
    · intro x _; rfl
  rw [h1]
  have hsub :
      Finset.range (q.1 + 1) ×ˢ Finset.range (q.2 + 1) ⊆
        (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  refine (Finset.sum_subset hsub ?_).symm.trans ?_
  · intro p hp hnot
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
    simp only [f]
    rcases hnot with h1' | h2'
    · rw [hA p.1 q.1 (by omega), zero_mul]
    · rw [hB p.2 q.2 (by omega), mul_zero]
  · rw [Finset.sum_product]

private lemma eval1_prod {α : Type*} (s : Finset α) (f : α → BiSeries)
    (hf : ∀ a ∈ s, IsTriangular (f a)) :
    eval1 (∏ a ∈ s, f a) = ∏ a ∈ s, eval1 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval1_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      rw [eval1_mul (hf a (Finset.mem_insert_self a s))
        (isTriangular_prod s f fun b hb => hf b (Finset.mem_insert_of_mem hb))]
      rw [ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma eval1_C_qVar_pow_mul_xVar_pow {a b : ℕ} (h : b ≤ a) :
    eval1 (C (qVar ^ a) * xVar ^ b) = qVar ^ a := by
  ext n
  rw [coeff_eval1]
  by_cases hbn : b ≤ n
  · rw [Finset.sum_eq_single b]
    · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
    · intro d _ hdb
      rw [PowerSeries.coeff_C_mul_X_pow, if_neg hdb, map_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_range] at hd
    rw [PowerSeries.coeff_C_mul_X_pow, if_neg (by omega), map_zero]

private def HasLinearOrder (F : ℕ → BiSeries) : Prop :=
  ∀ n d : ℕ, d < n → PowerSeries.coeff d (F n) = 0

private def sumBiSeries (F : ℕ → BiSeries) : BiSeries :=
  PowerSeries.mk fun d => ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (F n)

private lemma coeff_sumBiSeries (F : ℕ → BiSeries) (d : ℕ) :
    PowerSeries.coeff d (sumBiSeries F) =
      ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (F n) :=
  PowerSeries.coeff_mk d _

private lemma coeff_sumBiSeries_eq {F : ℕ → BiSeries} (hF : HasLinearOrder F)
    {d M : ℕ} (hd : d ≤ M) :
    PowerSeries.coeff d (sumBiSeries F) =
      ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff d (F n) := by
  rw [coeff_sumBiSeries]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) ?_
  intro n _ hn_not
  rw [Finset.mem_range] at hn_not
  exact hF n d (by omega)

private lemma sumBiSeries_congr {F G : ℕ → BiSeries} (h : ∀ n, F n = G n) :
    sumBiSeries F = sumBiSeries G := by
  ext d
  simp only [coeff_sumBiSeries, h]

private lemma sumBiSeries_add (F G : ℕ → BiSeries) :
    sumBiSeries F + sumBiSeries G = sumBiSeries (fun n => F n + G n) := by
  ext d
  simp only [map_add, coeff_sumBiSeries, Finset.sum_add_distrib]

private lemma sumBiSeries_sub (F G : ℕ → BiSeries) :
    sumBiSeries F - sumBiSeries G = sumBiSeries (fun n => F n - G n) := by
  ext d
  simp only [map_sub, coeff_sumBiSeries, Finset.sum_sub_distrib]

private lemma mul_sumBiSeries {A : BiSeries} {F : ℕ → BiSeries} (hF : HasLinearOrder F) :
    A * sumBiSeries F = sumBiSeries (fun n => A * F n) := by
  apply PowerSeries.ext
  intro d
  rw [PowerSeries.coeff_mul, coeff_sumBiSeries]
  have h1 :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (sumBiSeries F) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ n ∈ Finset.range (d + 1),
          PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (F n) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p.2 ≤ d := le_of_add_le_right (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).le
    rw [coeff_sumBiSeries_eq hF hp2, Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => (PowerSeries.coeff_mul d A (F n)).symm

private lemma scaleX_sumBiSeries (r : ℕ) (F : ℕ → BiSeries) :
    scaleX r (sumBiSeries F) = sumBiSeries (fun n => scaleX r (F n)) := by
  ext d
  simp only [coeff_scaleX, coeff_sumBiSeries, Finset.mul_sum]

private lemma sumBiSeries_shift {F : ℕ → BiSeries} (hF : HasLinearOrder F) (h0 : F 0 = 0) :
    sumBiSeries F = sumBiSeries (fun n => F (n + 1)) := by
  ext d
  rw [coeff_sumBiSeries_eq hF (Nat.le_succ d), Finset.sum_range_succ', h0, map_zero, add_zero,
    coeff_sumBiSeries]

private lemma hasLinearOrder_mul_xVar_pow {F : ℕ → BiSeries} {k : ℕ} (hk : 1 ≤ k) :
    HasLinearOrder (fun n => F n * xVar ^ (k * n)) := by
  intro n d hdn
  rw [PowerSeries.coeff_mul_X_pow', if_neg]
  have : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  omega

private lemma isTriangular_sumBiSeries {F : ℕ → BiSeries} (h : ∀ n, IsTriangular (F n)) :
    IsTriangular (sumBiSeries F) := by
  intro d n hnd
  rw [coeff_sumBiSeries, map_sum]
  exact Finset.sum_eq_zero fun k _ => h k d n hnd

private lemma coeff_eval1_sumBiSeries {F : ℕ → BiSeries} (hF : HasLinearOrder F)
    {n M : ℕ} (hn : n ≤ M) :
    PowerSeries.coeff n (eval1 (sumBiSeries F)) =
      ∑ k ∈ Finset.range (M + 1), PowerSeries.coeff n (eval1 (F k)) := by
  rw [coeff_eval1]
  have h1 :
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff d (sumBiSeries F)) =
        ∑ d ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (M + 1), PowerSeries.coeff n (PowerSeries.coeff d (F k)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_range] at hd
    rw [coeff_sumBiSeries_eq hF (M := M) (by omega), map_sum]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => (coeff_eval1 (F k) n).symm

/-! ### Section 4: Euler series, Andrews J and S families, and q-difference uniqueness -/

private def eulerE : BiSeries :=
  PowerSeries.mk fun d => qVar ^ d * invPochhammer d

private lemma coeff_eulerE (d : ℕ) :
    PowerSeries.coeff d eulerE = qVar ^ d * invPochhammer d :=
  PowerSeries.coeff_mk d _

private lemma isTriangular_eulerE : IsTriangular eulerE := by
  intro d n hnd
  rw [coeff_eulerE]
  exact coeff_qVar_pow_mul_of_lt hnd

private lemma one_sub_mul_eulerE : (1 - C qVar * xVar) * eulerE = scaleX 1 eulerE := by
  apply PowerSeries.ext
  intro d
  cases d with
  | zero =>
      simp only [sub_mul, one_mul, map_sub, coeff_scaleX, mul_zero, pow_zero, PowerSeries.coeff_C_mul,
        mul_assoc, PowerSeries.coeff_zero_X_mul, sub_zero]
  | succ d =>
      rw [sub_mul, one_mul, map_sub, coeff_scaleX, coeff_eulerE, one_mul]
      have hterm : PowerSeries.coeff (d + 1) (C qVar * xVar * eulerE) =
          qVar * (qVar ^ d * invPochhammer d) := by
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_eulerE]
      rw [hterm, ← one_sub_qVar_pow_mul_invPochhammer_succ d]
      rw [pow_succ']
      ring

private def xqPoch (n : ℕ) : BiSeries :=
  ∏ j ∈ Finset.range n, (1 - C (qVar ^ (j + 1)) * xVar)

private lemma xqPoch_zero : xqPoch 0 = 1 := by simp [xqPoch]

private lemma xqPoch_succ (n : ℕ) :
    xqPoch (n + 1) = xqPoch n * (1 - C (qVar ^ (n + 1)) * xVar) :=
  Finset.prod_range_succ _ n

private lemma isTriangular_xqPoch (n : ℕ) : IsTriangular (xqPoch n) := by
  refine isTriangular_prod _ _ fun j _ => ?_
  refine isTriangular_sub isTriangular_one ?_
  simpa using isTriangular_C_qVar_pow_mul_xVar_pow (a := j + 1) (b := 1) (Nat.succ_pos j)

private lemma one_sub_mul_scaleX_xqPoch (n : ℕ) :
    (1 - C qVar * xVar) * scaleX 1 (xqPoch n) = xqPoch (n + 1) := by
  simp only [xqPoch, map_prod, map_sub, map_one, map_mul, scaleX_C, scaleX_xVar]
  rw [Finset.prod_range_succ']
  simp only [Nat.zero_add, pow_one]
  rw [mul_comm]
  refine congrArg (· * (1 - C qVar * xVar)) (Finset.prod_congr rfl fun j _ => ?_)
  rw [← mul_assoc, ← map_mul, ← pow_succ]

private lemma xqPoch_mul_eulerE : ∀ N : ℕ, xqPoch N * eulerE = scaleX N eulerE
  | 0 => by simp [xqPoch_zero, scaleX_zero]
  | N + 1 => by
      rw [← one_sub_mul_scaleX_xqPoch N]
      calc
        (1 - C qVar * xVar) * scaleX 1 (xqPoch N) * eulerE
            = scaleX 1 (xqPoch N) * ((1 - C qVar * xVar) * eulerE) := by ring
        _ = scaleX 1 (xqPoch N) * scaleX 1 eulerE := by rw [one_sub_mul_eulerE]
        _ = scaleX 1 (xqPoch N * eulerE) := (map_mul (scaleX 1) _ _).symm
        _ = scaleX 1 (scaleX N eulerE) := by rw [xqPoch_mul_eulerE N]
        _ = scaleX (N + 1) eulerE := by rw [scaleX_comp, add_comm]

private lemma eval1_xqPoch (n : ℕ) : eval1 (xqPoch n) = pochhammer n := by
  simp only [xqPoch, pochhammer]
  rw [eval1_prod _ _ fun j _ => isTriangular_sub isTriangular_one
    (by simpa using isTriangular_C_qVar_pow_mul_xVar_pow (a := j + 1) (b := 1) (Nat.succ_pos j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [eval1_sub, eval1_one]
  have h1 : eval1 (C (qVar ^ (j + 1)) * xVar) = qVar ^ (j + 1) := by
    simpa using eval1_C_qVar_pow_mul_xVar_pow (a := j + 1) (b := 1) (Nat.succ_pos j)
  rw [h1]

private lemma coeff_eval1_scaleX_eulerE {N n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (eval1 (scaleX N eulerE)) = PowerSeries.coeff n 1 := by
  rw [coeff_eval1]
  rw [Finset.sum_eq_single 0]
  · simp [coeff_scaleX, coeff_eulerE, invPochhammer]
  · intro d _ hd0
    rw [coeff_scaleX, coeff_eulerE, ← mul_assoc, ← pow_add]
    have hlt : n < N * d + d := by
      have h1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      nlinarith
    exact coeff_qVar_pow_mul_of_lt hlt
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

private def andrewsJTerm (k i n : ℕ) : BiSeries :=
  (-1 : BiSeries) ^ n *
    C (invPochhammer n * qVar ^ ((2 * k + 1) * tri n - i * n)) *
    xqPoch n * xVar ^ (k * n) * (1 - C (qVar ^ ((2 * n + 1) * i)) * xVar ^ i)

private def andrewsJ (k i : ℕ) : BiSeries :=
  sumBiSeries (andrewsJTerm k i)

private lemma hasLinearOrder_andrewsJTerm {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    HasLinearOrder (andrewsJTerm k i) := by
  have h := hasLinearOrder_mul_xVar_pow (k := k) hk
    (F := fun n => (-1 : BiSeries) ^ n *
      C (invPochhammer n * qVar ^ ((2 * k + 1) * tri n - i * n)) * xqPoch n *
      (1 - C (qVar ^ ((2 * n + 1) * i)) * xVar ^ i))
  intro n d hdn
  have heq : andrewsJTerm k i n =
      ((-1 : BiSeries) ^ n *
        C (invPochhammer n * qVar ^ ((2 * k + 1) * tri n - i * n)) * xqPoch n *
        (1 - C (qVar ^ ((2 * n + 1) * i)) * xVar ^ i)) * xVar ^ (k * n) := by
    unfold andrewsJTerm; ring
  rw [heq]
  exact h n d hdn

private lemma mul_le_odd_mul_tri {k i : ℕ} (hi : i ≤ k) (n : ℕ) :
    k * n + i * n ≤ (2 * k + 1) * tri n := by
  cases n with
  | zero => simp [tri_zero]
  | succ n =>
      have ht := two_mul_tri (n + 1)
      have h2 : 2 * ((2 * k + 1) * tri (n + 1)) = (2 * k + 1) * ((n + 1) * (n + 2)) := by
        calc
          2 * ((2 * k + 1) * tri (n + 1)) = (2 * k + 1) * (2 * tri (n + 1)) := by ring
          _ = (2 * k + 1) * ((n + 1) * (n + 2)) := by rw [ht]
      have hge : 2 * (n + 1) ≤ (n + 1) * (n + 2) := by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left (n + 1) (by omega)
      have hki : k + i ≤ 2 * k + 1 := by omega
      have hstep : 2 * (k * (n + 1) + i * (n + 1)) = (k + i) * (2 * (n + 1)) := by ring
      have hmul : (k + i) * (2 * (n + 1)) ≤ (2 * k + 1) * ((n + 1) * (n + 2)) :=
        Nat.mul_le_mul hki hge
      omega

private lemma alg_mul_sub_comm {R : Type*} [CommRing R] (a b c : R) :
    (1 - a) * b * c = b * c * (1 - a) := by ring

private lemma alg_J1_split {R : Type*} [CommRing R] (u s a b p x c d y : R) :
    u * (s * a * p * (b * x) * (1 - c * (d * y))) =
      s * (a * b) * (u * p) * x * (1 - (c * d) * y) := by ring

private lemma alg_J1_expand {R : Type*} [CommRing R] (s a p x c y : R) :
    s * a * p * x * (1 - c * y) =
      s * a * p * x + (s * (-1)) * (a * c) * p * (x * y) := by ring

private lemma alg_J1_combine {R : Type*} [CommRing R] (s a p x q1 q2 y : R) :
    s * a * p * x * (1 - (q1 * q2) * y) =
      s * (a * q1) * (p * (1 - q2 * y)) * x + s * (a * (1 - q1)) * p * x := by ring

private lemma alg_Jsub_split {R : Type*} [CommRing R] (s a qn p x qi qim1 q1 xi xim1 y : R)
    (hxi : xi = xim1 * y) (hq : qn * qim1 * q1 = qi) :
    s * a * p * x * (1 - qi * xi) - s * (a * qn) * p * x * (1 - qim1 * xim1) =
      s * (a * (1 - qn)) * p * x +
        s * (a * (qn * qim1)) * (p * (1 - q1 * y)) * (x * xim1) := by
  rw [hxi, ← hq]; ring

private lemma alg_Jsub_combine {R : Type*} [CommRing R]
    (s a p x c1 c2 y : R) :
    (s * (-1)) * (a * (c1 * c2)) * p * (x * y) + s * a * p * x =
      s * a * p * x * (1 - (c1 * c2) * y) := by ring

private lemma alg_Jsub_rhs {R : Type*} [CommRing R]
    (qim xim u s a p qkm xkm c1 c2 y : R) :
    s * (qim * a * qkm) * (u * p) * (xim * xkm) * (1 - (c1 * c2) * y) =
      qim * xim * u * (s * a * p * (qkm * xkm) * (1 - c1 * (c2 * y))) := by ring

private lemma alg_Srec_mid {R : Type*} [CommRing R]
    (a b c d e f g h u v : R) :
    (a * b * c) * (d * e) * u + (a * b * c * f * g) * (d * e * h) * v =
      b * e * (a * (c * d) * (u + f * (g * h) * v)) := by ring

private lemma isTriangular_andrewsJTerm {k i : ℕ} (hi : i ≤ k) (n : ℕ) :
    IsTriangular (andrewsJTerm k i n) := by
  have hle : k * n ≤ (2 * k + 1) * tri n - i * n := by
    have := mul_le_odd_mul_tri hi n
    omega
  have h1 : IsTriangular (C (qVar ^ ((2 * k + 1) * tri n - i * n)) * xVar ^ (k * n)) :=
    isTriangular_C_qVar_pow_mul_xVar_pow hle
  have h2 : IsTriangular (1 - C (qVar ^ ((2 * n + 1) * i)) * xVar ^ i) :=
    isTriangular_sub isTriangular_one
      (isTriangular_C_qVar_pow_mul_xVar_pow (by nlinarith))
  have h3 : IsTriangular ((-1 : BiSeries) ^ n) := by
    rw [show (-1 : BiSeries) ^ n = C ((-1 : QSeries) ^ n) by simp]
    exact isTriangular_C _
  have hrearr :
      andrewsJTerm k i n =
        (-1 : BiSeries) ^ n * C (invPochhammer n) * xqPoch n *
          (C (qVar ^ ((2 * k + 1) * tri n - i * n)) * xVar ^ (k * n)) *
          (1 - C (qVar ^ ((2 * n + 1) * i)) * xVar ^ i) := by
    unfold andrewsJTerm
    rw [map_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hrearr]
  exact isTriangular_mul
    (isTriangular_mul (isTriangular_mul (isTriangular_mul h3 (isTriangular_C _)) (isTriangular_xqPoch n)) h1)
    h2

private lemma isTriangular_andrewsJ {k i : ℕ} (hi : i ≤ k) :
    IsTriangular (andrewsJ k i) :=
  isTriangular_sumBiSeries (isTriangular_andrewsJTerm hi)

private lemma coeff_zero_andrewsJ {k i : ℕ} (hi : 1 ≤ i) :
    PowerSeries.coeff 0 (andrewsJ k i) = 1 := by
  rw [andrewsJ, coeff_sumBiSeries]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, andrewsJTerm, tri_zero, mul_zero,
    Nat.zero_sub, pow_zero, one_mul, xqPoch_zero, mul_one]
  rw [show invPochhammer 0 = 1 by simp [invPochhammer], map_one, one_mul]
  rw [map_sub, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_C_mul_X_pow,
    if_neg (by omega), sub_zero]

private lemma andrewsJ_one {k : ℕ} (hk : 1 ≤ k) :
    andrewsJ k 1 = (1 - C qVar * xVar) * scaleX 1 (andrewsJ k k) := by
  rw [andrewsJ, andrewsJ, scaleX_sumBiSeries]
  have hlin : HasLinearOrder (fun n => scaleX 1 (andrewsJTerm k k n)) := by
    intro n d hdn
    rw [coeff_scaleX, hasLinearOrder_andrewsJTerm hk k n d hdn, mul_zero]
  rw [mul_sumBiSeries hlin]
  let A : ℕ → BiSeries := fun n =>
    (-1 : BiSeries) ^ n * C (invPochhammer n * qVar ^ ((2 * k + 1) * tri n)) *
      xqPoch (n + 1) * xVar ^ (k * n)
  let B : ℕ → BiSeries := fun n =>
    match n with
    | 0 => 0
    | m + 1 =>
        (-1 : BiSeries) ^ (m + 1) *
          C (invPochhammer m * qVar ^ ((2 * k + 1) * tri m + 2 * k * (m + 1))) *
          xqPoch (m + 1) * xVar ^ (k * (m + 1))
  have hBlin : HasLinearOrder B := by
    intro n d hdn
    cases n with
    | zero => omega
    | succ m =>
        exact hasLinearOrder_mul_xVar_pow hk
          (F := fun t => (-1 : BiSeries) ^ t *
            C (invPochhammer (t - 1) * qVar ^ ((2 * k + 1) * tri (t - 1) + 2 * k * t)) *
            xqPoch t) (m + 1) d hdn
  have hsplit :
      (fun n => (1 - C qVar * xVar) * scaleX 1 (andrewsJTerm k k n)) =
        fun n => A n + B (n + 1) := by
    funext n
    simp only [andrewsJTerm, A, B, (scaleX 1).map_mul, (scaleX 1).map_sub, (scaleX 1).map_one,
      scaleX_C, scaleX_xVar_pow, one_mul]
    rw [show scaleX 1 ((-1 : BiSeries) ^ n) = (-1 : BiSeries) ^ n by simp]
    have hxq := one_sub_mul_scaleX_xqPoch n
    have hexp1 : (2 * k + 1) * tri n - k * n + k * n = (2 * k + 1) * tri n := by
      have := mul_le_odd_mul_tri (le_refl k) n
      omega
    have hpow1 : C (invPochhammer n * qVar ^ ((2 * k + 1) * tri n - k * n)) *
        C (qVar ^ (k * n)) = C (invPochhammer n * qVar ^ ((2 * k + 1) * tri n)) := by
      rw [← map_mul, mul_assoc, ← pow_add, hexp1]
    have hpow2 : C (qVar ^ ((2 * n + 1) * k)) * C (qVar ^ k) =
        C (qVar ^ (2 * k * (n + 1))) := by
      rw [← map_mul, ← pow_add]
      congr 2; ring
    have hpow3 : C (invPochhammer n * qVar ^ ((2 * k + 1) * tri n)) *
        C (qVar ^ (2 * k * (n + 1))) =
        C (invPochhammer n * qVar ^ ((2 * k + 1) * tri n + 2 * k * (n + 1))) := by
      rw [← map_mul, mul_assoc, ← pow_add]
    have hxpow : xVar ^ (k * n) * xVar ^ k = xVar ^ (k * (n + 1)) := by
      rw [← pow_add, show k * n + k = k * (n + 1) by ring]
    rw [alg_J1_split, hpow1, hxq, hpow2, alg_J1_expand, ← pow_succ, hpow3, hxpow]
  rw [hsplit, ← sumBiSeries_add, ← sumBiSeries_shift hBlin rfl, sumBiSeries_add]
  refine sumBiSeries_congr fun n => ?_
  cases n with
  | zero =>
      simp only [andrewsJTerm, A, B, tri_zero, mul_zero, Nat.zero_sub, pow_zero, one_mul,
        xqPoch_zero, xqPoch_succ, mul_one, add_zero, zero_add, pow_one]
  | succ m =>
      simp only [andrewsJTerm, A, B]
      have htri : (2 * k + 1) * tri (m + 1) - 1 * (m + 1) =
          (2 * k + 1) * tri m + 2 * k * (m + 1) := by
        rw [tri_succ]
        have : (2 * k + 1) * (tri m + (m + 1)) = (2 * k + 1) * tri m + 2 * k * (m + 1) + (m + 1) := by
          ring
        omega
      have hexpA : (2 * k + 1) * tri (m + 1) =
          ((2 * k + 1) * tri m + 2 * k * (m + 1)) + (m + 1) := by
        rw [tri_succ]; ring
      rw [htri, hexpA, xqPoch_succ (m + 1), ← one_sub_qVar_pow_mul_invPochhammer_succ m]
      have hq1 : C (invPochhammer (m + 1) * qVar ^ ((2 * k + 1) * tri m + 2 * k * (m + 1) + (m + 1))) =
          C (invPochhammer (m + 1) * qVar ^ ((2 * k + 1) * tri m + 2 * k * (m + 1))) *
            C (qVar ^ (m + 1)) := by
        rw [← map_mul]
        congr 1
        rw [pow_add, ← mul_assoc]
      have hq2 : C ((1 - qVar ^ (m + 1)) * invPochhammer (m + 1) *
            qVar ^ ((2 * k + 1) * tri m + 2 * k * (m + 1))) =
          C (invPochhammer (m + 1) * qVar ^ ((2 * k + 1) * tri m + 2 * k * (m + 1))) *
            (1 - C (qVar ^ (m + 1))) := by
        rw [map_mul, map_mul, map_sub, map_one, map_mul]
        exact alg_mul_sub_comm _ _ _
      have hq3 : C (qVar ^ (m + 1)) * C (qVar ^ (m + 1 + 1)) =
          C (qVar ^ ((2 * (m + 1) + 1) * 1)) := by
        rw [← map_mul, ← pow_add]
        congr 2; omega
      rw [hq1, hq2, ← hq3, pow_one]
      exact alg_J1_combine _ _ _ _ _ _ _

private lemma andrewsJ_sub {k i : ℕ} (hk : 1 ≤ k) (hi2 : 2 ≤ i) (hik : i ≤ k) :
    andrewsJ k i - andrewsJ k (i - 1) =
      C (qVar ^ (i - 1)) * xVar ^ (i - 1) * (1 - C qVar * xVar) *
        scaleX 1 (andrewsJ k (k - i + 1)) := by
  rw [andrewsJ, andrewsJ, andrewsJ, sumBiSeries_sub, scaleX_sumBiSeries]
  have hlinR : HasLinearOrder (fun n => scaleX 1 (andrewsJTerm k (k - i + 1) n)) := by
    intro n d hdn
    rw [coeff_scaleX, hasLinearOrder_andrewsJTerm hk (k - i + 1) n d hdn, mul_zero]
  rw [mul_sumBiSeries hlinR]
  let P : ℕ → BiSeries := fun n =>
    (-1 : BiSeries) ^ n *
      C ((1 - qVar ^ n) * invPochhammer n * qVar ^ ((2 * k + 1) * tri n - i * n)) *
      xqPoch n * xVar ^ (k * n)
  let Q : ℕ → BiSeries := fun n =>
    (-1 : BiSeries) ^ n *
      C (invPochhammer n * qVar ^ ((2 * k + 1) * tri n + (i - 1) * (n + 1))) *
      xqPoch (n + 1) * xVar ^ (k * n + (i - 1))
  have hPlin : HasLinearOrder P := by
    exact hasLinearOrder_mul_xVar_pow hk
      (F := fun n => (-1 : BiSeries) ^ n *
        C ((1 - qVar ^ n) * invPochhammer n * qVar ^ ((2 * k + 1) * tri n - i * n)) * xqPoch n)
  have hP0 : P 0 = 0 := by simp [P]
  have hLHS_split : (fun n => andrewsJTerm k i n - andrewsJTerm k (i - 1) n) =
      fun n => P n + Q n := by
    funext n
    simp only [andrewsJTerm, P, Q, xqPoch_succ]
    have hbase : i * n ≤ (2 * k + 1) * tri n := by
      have := mul_le_odd_mul_tri hik n
      omega
    have hexp_prev : (2 * k + 1) * tri n - (i - 1) * n =
        ((2 * k + 1) * tri n - i * n) + n := by
      have : (i - 1) * n + n = i * n := by
        cases i with
        | zero => omega
        | succ i' => simp only [Nat.add_sub_cancel]; ring
      omega
    have hexp_Q : (2 * k + 1) * tri n + (i - 1) * (n + 1) =
        ((2 * k + 1) * tri n - i * n) + ((2 * n + 1) * (i - 1) + n) := by
      have h1 : (i - 1) * (n + 1) + i * n = (2 * n + 1) * (i - 1) + n := by
        cases i with
        | zero => omega
        | succ i' => simp only [Nat.add_sub_cancel]; ring
      omega
    have hexp_Qi : ((2 * n + 1) * (i - 1) + n) + (n + 1) = (2 * n + 1) * i := by
      cases i with
      | zero => omega
      | succ i' => simp only [Nat.add_sub_cancel]; ring
    have hxi : xVar ^ i = xVar ^ (i - 1) * xVar := by
      cases i with
      | zero => omega
      | succ i' => simp [pow_succ]
    have hxkn : xVar ^ (k * n + (i - 1)) = xVar ^ (k * n) * xVar ^ (i - 1) := pow_add _ _ _
    set E := (2 * k + 1) * tri n - i * n
    have hC1 : C (invPochhammer n * qVar ^ (E + n)) =
        C (invPochhammer n * qVar ^ E) * C (qVar ^ n) := by
      rw [← map_mul, mul_assoc, ← pow_add]
    have hC2 : C ((1 - qVar ^ n) * invPochhammer n * qVar ^ E) =
        C (invPochhammer n * qVar ^ E) * (1 - C (qVar ^ n)) := by
      rw [map_mul, map_mul, map_sub, map_one, map_mul]
      exact alg_mul_sub_comm _ _ _
    have hC3 : C (invPochhammer n * qVar ^ (E + ((2 * n + 1) * (i - 1) + n))) =
        C (invPochhammer n * qVar ^ E) * (C (qVar ^ n) * C (qVar ^ ((2 * n + 1) * (i - 1)))) := by
      rw [← map_mul, ← map_mul, mul_assoc, ← pow_add, ← pow_add, add_comm n]
    have hC5 : C (qVar ^ n) * C (qVar ^ ((2 * n + 1) * (i - 1))) * C (qVar ^ (n + 1)) =
        C (qVar ^ ((2 * n + 1) * i)) := by
      rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, add_comm n, hexp_Qi]
    rw [hexp_prev, hexp_Q, hC1, hC2, hC3, hxkn]
    exact alg_Jsub_split _ _ _ _ _ _ _ _ _ _ _ hxi hC5
  rw [hLHS_split, ← sumBiSeries_add, sumBiSeries_shift hPlin hP0, sumBiSeries_add]
  refine sumBiSeries_congr fun m => ?_
  simp only [P, Q, andrewsJTerm, (scaleX 1).map_mul, (scaleX 1).map_sub, (scaleX 1).map_one,
    scaleX_C, scaleX_xVar_pow, one_mul]
  rw [show scaleX 1 ((-1 : BiSeries) ^ m) = (-1 : BiSeries) ^ m by simp]
  rw [one_sub_qVar_pow_mul_invPochhammer_succ m]
  have hxq := one_sub_mul_scaleX_xqPoch m
  have hexp_R1 :
      (i - 1) + (((2 * k + 1) * tri m - (k - i + 1) * m) + k * m) =
        (2 * k + 1) * tri m + (i - 1) * (m + 1) := by
    have hle1 : (k - i + 1) * m ≤ (2 * k + 1) * tri m := by
      have := mul_le_odd_mul_tri (k := k) (i := k - i + 1) (by omega) m
      omega
    have hadd : (k - i + 1) * m + (i - 1) * m = k * m := by
      rw [← Nat.add_mul]
      congr 1; omega
    have hstep : (i - 1) * (m + 1) = (i - 1) + (i - 1) * m := by ring
    omega
  have hexp_R2 :
      ((2 * k + 1) * tri m + (i - 1) * (m + 1)) + ((2 * m + 1) * (k - i + 1) + (k - i + 1)) =
        (2 * k + 1) * tri (m + 1) - i * (m + 1) := by
    rw [tri_succ]
    have h1 : (2 * k + 1) * (tri m + (m + 1)) = (2 * k + 1) * tri m + (2 * k + 1) * (m + 1) := by
      ring
    have h2' : (i - 1) * (m + 1) + ((2 * m + 1) * (k - i + 1) + (k - i + 1)) + i * (m + 1) =
        (2 * k + 1) * (m + 1) := by
      have hki : (i - 1) + 2 * (k - i + 1) + i = 2 * k + 1 := by omega
      calc
        (i - 1) * (m + 1) + ((2 * m + 1) * (k - i + 1) + (k - i + 1)) + i * (m + 1)
            = ((i - 1) + 2 * (k - i + 1) + i) * (m + 1) := by ring
        _ = (2 * k + 1) * (m + 1) := by rw [hki]
    omega
  have hx1 : xVar ^ (i - 1) * xVar ^ (k * m) = xVar ^ (k * m + (i - 1)) := by
    rw [← pow_add, add_comm]
  have hx2 : xVar ^ (k * m + (i - 1)) * xVar ^ (k - i + 1) = xVar ^ (k * (m + 1)) := by
    rw [← pow_add]
    congr 1
    have : (i - 1) + (k - i + 1) = k := by omega
    linarith
  have hC1 :
      C (qVar ^ (i - 1)) *
        C (invPochhammer m * qVar ^ ((2 * k + 1) * tri m - (k - i + 1) * m)) *
        C (qVar ^ (k * m)) =
      C (invPochhammer m * qVar ^ ((2 * k + 1) * tri m + (i - 1) * (m + 1))) := by
    rw [← map_mul, ← map_mul]
    congr 1
    calc
      qVar ^ (i - 1) * (invPochhammer m * qVar ^ ((2 * k + 1) * tri m - (k - i + 1) * m)) *
          qVar ^ (k * m)
          = invPochhammer m *
              (qVar ^ (i - 1) *
                (qVar ^ ((2 * k + 1) * tri m - (k - i + 1) * m) * qVar ^ (k * m))) := by ring
      _ = invPochhammer m * qVar ^ ((2 * k + 1) * tri m + (i - 1) * (m + 1)) := by
            rw [← pow_add, ← pow_add, hexp_R1]
  have hC2 :
      C (invPochhammer m * qVar ^ ((2 * k + 1) * tri m + (i - 1) * (m + 1))) *
        (C (qVar ^ ((2 * m + 1) * (k - i + 1))) * C (qVar ^ (k - i + 1))) =
      C (invPochhammer m * qVar ^ ((2 * k + 1) * tri (m + 1) - i * (m + 1))) := by
    rw [← map_mul, ← map_mul]
    congr 1
    rw [mul_assoc, ← pow_add, ← pow_add, hexp_R2]
  rw [pow_succ, ← hC2, ← hx2, alg_Jsub_combine, ← hxq, ← hC1, ← hx1]
  exact alg_Jsub_rhs _ _ _ _ _ _ _ _ _ _ _

private def andrewsH (k i : ℕ) : BiSeries :=
  eulerE * andrewsJ k i

private lemma coeff_zero_andrewsH {k i : ℕ} (hi : 1 ≤ i) :
    PowerSeries.coeff 0 (andrewsH k i) = 1 := by
  rw [andrewsH, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_eulerE, coeff_zero_andrewsJ hi]
  simp [invPochhammer]

private lemma andrewsH_one {k : ℕ} (hk : 1 ≤ k) :
    andrewsH k 1 = scaleX 1 (andrewsH k k) := by
  rw [andrewsH, andrewsH, andrewsJ_one hk, map_mul, ← one_sub_mul_eulerE]
  ring

private lemma andrewsH_sub {k i : ℕ} (hk : 1 ≤ k) (hi2 : 2 ≤ i) (hik : i ≤ k) :
    andrewsH k i - andrewsH k (i - 1) =
      C (qVar ^ (i - 1)) * xVar ^ (i - 1) * scaleX 1 (andrewsH k (k - i + 1)) := by
  rw [andrewsH, andrewsH, andrewsH, ← mul_sub, andrewsJ_sub hk hi2 hik, map_mul,
    ← one_sub_mul_eulerE]
  ring

private def andrewsS : ℕ → ℕ → BiSeries
  | 0, _ => 1
  | m + 1, i =>
      sumBiSeries fun c =>
        C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - i) * c) * invPochhammer c) *
          xVar ^ ((m + 1) * c) *
          scaleX (2 * c) (andrewsS m (min i (m + 1)))

private lemma coeff_zero_andrewsS : ∀ (m i : ℕ), PowerSeries.coeff 0 (andrewsS m i) = 1
  | 0, _ => by simp [andrewsS]
  | m + 1, i => by
      rw [andrewsS, coeff_sumBiSeries]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero, pow_zero, scaleX_zero]
      rw [show invPochhammer 0 = 1 by simp [invPochhammer]]
      simp only [mul_one, map_one, one_mul]
      exact coeff_zero_andrewsS m (min i (m + 1))

private lemma alg_Srec_1 {R : Type*} [CommRing R] (a b x s : R) :
    a * b * x * s = a * (b * x) * s := by ring

private lemma alg_Srec_top {R : Type*} [CommRing R] (a b c x y s : R) :
    a * b * c * (x * y) * s = a * x * (b * (c * y) * s) := by ring

private lemma alg_Srec_UV {R : Type*} [CommRing R] (a b x u v : R) :
    a * x * u - b * x * v = a * x * (u - v) + (a - b) * x * v := by ring

private lemma alg_Srec_mid_full {R : Type*} [CommRing R]
    (a q1 q2 x1 x2 s1 a2 x3 s2 a0 x2' : R)
    (h1 : a * q1 * q2 = a0) (hx1 : x1 * x2 = x2') :
    a * x1 * (q1 * (q2 * x2) * s1) + a2 * x3 * s2 =
      a0 * x2' * s1 + a2 * x3 * s2 := by
  rw [← h1, ← hx1]; ring

private lemma alg_rearr5 {R : Type*} [CommRing R] (a b c d e : R) :
    a * (b * c) * d * e = a * b * d * (c * e) := by ring

private lemma alg_eval1_rearr {R : Type*} [CommRing R] (s a b p x f : R) :
    s * (a * b) * p * x * f = (s * a) * p * (b * x) * f := by ring

private lemma andrewsS_hasLinearOrder (m j : ℕ) (f : ℕ → QSeries) :
    HasLinearOrder fun c => C (f c) * xVar ^ ((m + 1) * c) *
      scaleX (2 * c) (andrewsS m j) := by
  have h := hasLinearOrder_mul_xVar_pow (k := m + 1) (Nat.succ_pos m)
    (F := fun c => C (f c) * scaleX (2 * c) (andrewsS m j))
  intro c d hcd
  dsimp only
  rw [show C (f c) * xVar ^ ((m + 1) * c) * scaleX (2 * c) (andrewsS m j) =
    (C (f c) * scaleX (2 * c) (andrewsS m j)) * xVar ^ ((m + 1) * c) by
    simp only [mul_assoc, mul_comm]]
  exact h c d hcd

private lemma andrewsS_rec_one (m : ℕ)
    (ih1 : andrewsS m 1 = scaleX 1 (andrewsS m (m + 1))) :
    andrewsS (m + 1) 1 = scaleX 1 (andrewsS (m + 1) (m + 2)) := by
  rw [andrewsS, andrewsS, scaleX_sumBiSeries]
  refine sumBiSeries_congr fun c => ?_
  have hmin1 : min 1 (m + 1) = 1 := Nat.min_eq_left (Nat.succ_pos m)
  have hmin2 : min (m + 2) (m + 1) = m + 1 := Nat.min_eq_right (Nat.le_succ _)
  rw [hmin1, hmin2, ih1, scaleX_comp, (scaleX 1).map_mul, (scaleX 1).map_mul,
    scaleX_C, scaleX_xVar_pow, scaleX_comp]
  have hexp : (m + 1) * c ^ 2 + (m + 2 - 1) * c =
      (m + 1) * c ^ 2 + 0 * c + 1 * ((m + 1) * c) := by
    rw [show m + 2 - 1 = m + 1 by omega]; ring
  have hC : C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - 1) * c) * invPochhammer c) =
      C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - (m + 2)) * c) * invPochhammer c) *
        C (qVar ^ (1 * ((m + 1) * c))) := by
    rw [Nat.sub_self, ← map_mul]
    congr 1
    rw [hexp, pow_add]
    ring
  rw [hC, show 2 * c + 1 = 1 + 2 * c by omega]
  exact alg_Srec_1 _ _ _ _

private lemma andrewsS_rec_top (m : ℕ)
    (ih1 : andrewsS m 1 = scaleX 1 (andrewsS m (m + 1))) :
    andrewsS (m + 1) (m + 2) - andrewsS (m + 1) (m + 2 - 1) =
      C (qVar ^ (m + 2 - 1)) * xVar ^ (m + 2 - 1) *
        scaleX 1 (andrewsS (m + 1) (m + 1 + 2 - (m + 2))) := by
  rw [show m + 1 + 2 - (m + 2) = 1 by omega]
  rw [andrewsS, andrewsS, andrewsS, sumBiSeries_sub, scaleX_sumBiSeries]
  have hlinR : HasLinearOrder (fun c =>
      scaleX 1 (C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - 1) * c) * invPochhammer c) *
        xVar ^ ((m + 1) * c) * scaleX (2 * c) (andrewsS m (min 1 (m + 1))))) := by
    intro c d hcd
    dsimp only
    have h0 := andrewsS_hasLinearOrder m (min 1 (m + 1))
      (fun c => qVar ^ ((m + 1) * c ^ 2 + (m + 2 - 1) * c) * invPochhammer c) c d hcd
    dsimp only at h0
    rw [coeff_scaleX, h0, mul_zero]
  rw [mul_sumBiSeries hlinR]
  have hminA : min (m + 2) (m + 1) = m + 1 := Nat.min_eq_right (Nat.le_succ _)
  have hminB : min (m + 2 - 1) (m + 1) = m + 1 := by simp
  have hminC : min 1 (m + 1) = 1 := Nat.min_eq_left (Nat.succ_pos m)
  let D : ℕ → BiSeries := fun c =>
    C (qVar ^ ((m + 1) * c ^ 2) * ((1 - qVar ^ c) * invPochhammer c)) *
      xVar ^ ((m + 1) * c) * scaleX (2 * c) (andrewsS m (m + 1))
  have hD_eq :
      (fun c =>
        C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - (m + 2)) * c) * invPochhammer c) *
          xVar ^ ((m + 1) * c) * scaleX (2 * c) (andrewsS m (min (m + 2) (m + 1))) -
        C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - (m + 2 - 1)) * c) * invPochhammer c) *
          xVar ^ ((m + 1) * c) * scaleX (2 * c) (andrewsS m (min (m + 2 - 1) (m + 1)))) = D := by
    funext c
    simp only [D, hminA, hminB, Nat.sub_self, zero_mul, add_zero]
    have hsub1 : m + 2 - (m + 2 - 1) = 1 := by omega
    rw [hsub1, one_mul, pow_add, ← sub_mul, ← sub_mul]
    congr 2
    rw [← map_sub]
    congr 1; ring
  have hDlin : HasLinearOrder D := andrewsS_hasLinearOrder m (m + 1) _
  have hD0 : D 0 = 0 := by simp [D]
  rw [hD_eq, sumBiSeries_shift hDlin hD0]
  refine sumBiSeries_congr fun r => ?_
  simp only [D, hminC, (scaleX 1).map_mul, scaleX_C, scaleX_xVar_pow, scaleX_comp]
  rw [one_sub_qVar_pow_mul_invPochhammer_succ r]
  rw [show 2 * (r + 1) = (1 + 2 * r) + 1 by omega, ← scaleX_comp, ← ih1]
  have hxpow : xVar ^ ((m + 1) * (r + 1)) = xVar ^ (m + 1) * xVar ^ ((m + 1) * r) := by
    rw [← pow_add]; congr 1; ring
  have hexp : (m + 1) * (r + 1) ^ 2 =
      (m + 1) + ((m + 1) * r ^ 2 + (m + 2 - 1) * r) + 1 * ((m + 1) * r) := by
    have : m + 2 - 1 = m + 1 := by omega
    rw [this]; ring
  have hC :
      C (qVar ^ ((m + 1) * (r + 1) ^ 2) * invPochhammer r) =
        C (qVar ^ (m + 1)) *
          C (qVar ^ ((m + 1) * r ^ 2 + (m + 2 - 1) * r) * invPochhammer r) *
          C (qVar ^ (1 * ((m + 1) * r))) := by
    rw [← map_mul, ← map_mul]
    congr 1
    rw [hexp, pow_add, pow_add]
    ring
  rw [show m + 2 - 1 = m + 1 by omega, hxpow, hC]
  exact alg_Srec_top _ _ _ _ _ _

private lemma andrewsS_rec_mid (m i : ℕ) (hi2 : 2 ≤ i) (him : i ≤ m + 1)
    (ih2 : ∀ j : ℕ, 2 ≤ j → j ≤ m + 1 →
      andrewsS m j - andrewsS m (j - 1) =
        C (qVar ^ (j - 1)) * xVar ^ (j - 1) * scaleX 1 (andrewsS m (m + 2 - j))) :
    andrewsS (m + 1) i - andrewsS (m + 1) (i - 1) =
      C (qVar ^ (i - 1)) * xVar ^ (i - 1) *
        scaleX 1 (andrewsS (m + 1) (m + 1 + 2 - i)) := by
  have hmin1 : min i (m + 1) = i := Nat.min_eq_left him
  have hmin2 : min (i - 1) (m + 1) = i - 1 := Nat.min_eq_left (by omega)
  have hmin3 : min (m + 3 - i) (m + 1) = m + 3 - i := Nat.min_eq_left (by omega)
  rw [show m + 1 + 2 - i = m + 3 - i by omega]
  rw [andrewsS, andrewsS, andrewsS, sumBiSeries_sub, scaleX_sumBiSeries]
  have hlinR : HasLinearOrder (fun c =>
      scaleX 1 (C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - (m + 3 - i)) * c) * invPochhammer c) *
        xVar ^ ((m + 1) * c) * scaleX (2 * c) (andrewsS m (min (m + 3 - i) (m + 1))))) := by
    intro c d hcd
    dsimp only
    have h0 := andrewsS_hasLinearOrder m (min (m + 3 - i) (m + 1))
      (fun c => qVar ^ ((m + 1) * c ^ 2 + (m + 2 - (m + 3 - i)) * c) * invPochhammer c) c d hcd
    dsimp only at h0
    rw [coeff_scaleX, h0, mul_zero]
  rw [mul_sumBiSeries hlinR]
  let U : ℕ → BiSeries := fun c =>
    C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - i) * c) * invPochhammer c) *
      xVar ^ ((m + 1) * c) *
      scaleX (2 * c) (andrewsS m i - andrewsS m (i - 1))
  let V : ℕ → BiSeries := fun c =>
    C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - i) * c) * ((1 - qVar ^ c) * invPochhammer c)) *
      xVar ^ ((m + 1) * c) * scaleX (2 * c) (andrewsS m (i - 1))
  have hUV :
      (fun c =>
        C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - i) * c) * invPochhammer c) *
          xVar ^ ((m + 1) * c) * scaleX (2 * c) (andrewsS m (min i (m + 1))) -
        C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - (i - 1)) * c) * invPochhammer c) *
          xVar ^ ((m + 1) * c) * scaleX (2 * c) (andrewsS m (min (i - 1) (m + 1)))) =
      fun c => U c + V c := by
    funext c
    simp only [U, V, hmin1, hmin2, (scaleX (2 * c)).map_sub]
    have hCsub :
        C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - i) * c) * ((1 - qVar ^ c) * invPochhammer c)) =
          C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - i) * c) * invPochhammer c) -
            C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - (i - 1)) * c) * invPochhammer c) := by
      rw [← map_sub]
      congr 1
      have hexp : (m + 1) * c ^ 2 + (m + 2 - (i - 1)) * c =
          ((m + 1) * c ^ 2 + (m + 2 - i) * c) + c := by
        have : m + 2 - (i - 1) = (m + 2 - i) + 1 := by omega
        rw [this]; ring
      rw [hexp, pow_add]; ring
    rw [hCsub]
    exact alg_Srec_UV _ _ _ _ _
  have hVlin : HasLinearOrder V := andrewsS_hasLinearOrder m (i - 1) _
  have hV0 : V 0 = 0 := by simp [V]
  rw [hUV, ← sumBiSeries_add, sumBiSeries_shift hVlin hV0, sumBiSeries_add]
  refine sumBiSeries_congr fun r => ?_
  simp only [U, V, hmin3]
  rw [one_sub_qVar_pow_mul_invPochhammer_succ r]
  rw [ih2 i hi2 him]
  have hj2 : 2 ≤ m + 3 - i := by omega
  have hjm : m + 3 - i ≤ m + 1 := by omega
  have hihj := ih2 (m + 3 - i) hj2 hjm
  have hsub_j1 : m + 3 - i - 1 = m + 2 - i := by omega
  have hsub_j2 : m + 2 - (m + 3 - i) = i - 1 := by omega
  rw [hsub_j1, hsub_j2] at hihj
  have hSsplit :
      andrewsS m (m + 3 - i) =
        andrewsS m (m + 2 - i) +
          C (qVar ^ (m + 2 - i)) * xVar ^ (m + 2 - i) *
            scaleX 1 (andrewsS m (i - 1)) := eq_add_of_sub_eq' hihj
  simp only [(scaleX (2 * r)).map_mul, (scaleX 1).map_mul, scaleX_C, scaleX_xVar_pow,
    scaleX_comp]
  rw [hSsplit, (scaleX (1 + 2 * r)).map_add, (scaleX (1 + 2 * r)).map_mul,
    (scaleX (1 + 2 * r)).map_mul, scaleX_C, scaleX_xVar_pow, scaleX_comp]
  have hsub_r : m + 2 - (m + 3 - i) = i - 1 := by omega
  rw [hsub_r]
  have h12 : 2 * r + 1 = 1 + 2 * r := by omega
  have h22 : 2 * (r + 1) = (1 + 2 * r) + 1 := by omega
  rw [h12, h22]
  have hx2 : xVar ^ ((m + 1) * (r + 1)) =
      xVar ^ ((m + 1) * r) * xVar ^ (i - 1) * xVar ^ (m + 2 - i) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have : (i - 1) + (m + 2 - i) = m + 1 := by omega
    linarith
  have hq1 :
      C (qVar ^ ((m + 1) * r ^ 2 + (m + 2 - i) * r) * invPochhammer r) *
        C (qVar ^ (i - 1)) * C (qVar ^ (2 * r * (i - 1))) =
      C (qVar ^ ((m + 1) * r ^ 2 + (i - 1) * r) * invPochhammer r) *
        C (qVar ^ (i - 1)) *
        C (qVar ^ (1 * ((m + 1) * r))) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    have hexp :
        ((m + 1) * r ^ 2 + (m + 2 - i) * r) + (i - 1) + 2 * r * (i - 1) =
          ((m + 1) * r ^ 2 + (i - 1) * r) + (i - 1) + 1 * ((m + 1) * r) := by
      have : (m + 2 - i) + (i - 1) = m + 1 := by omega
      nlinarith
    calc
      qVar ^ ((m + 1) * r ^ 2 + (m + 2 - i) * r) * invPochhammer r *
          qVar ^ (i - 1) * qVar ^ (2 * r * (i - 1))
          = invPochhammer r *
              (qVar ^ ((m + 1) * r ^ 2 + (m + 2 - i) * r) *
                qVar ^ (i - 1) * qVar ^ (2 * r * (i - 1))) := by ring
      _ = invPochhammer r *
            (qVar ^ ((m + 1) * r ^ 2 + (i - 1) * r) * qVar ^ (i - 1) *
              qVar ^ (1 * ((m + 1) * r))) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp]
      _ = _ := by ring
  have hq2 :
      C (qVar ^ ((m + 1) * (r + 1) ^ 2 + (m + 2 - i) * (r + 1)) * invPochhammer r) =
      C (qVar ^ ((m + 1) * r ^ 2 + (i - 1) * r) * invPochhammer r) *
        C (qVar ^ (i - 1)) *
        C (qVar ^ (1 * ((m + 1) * r))) *
        C (qVar ^ (m + 2 - i)) * C (qVar ^ ((1 + 2 * r) * (m + 2 - i))) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    have hexp :
        (m + 1) * (r + 1) ^ 2 + (m + 2 - i) * (r + 1) =
          ((m + 1) * r ^ 2 + (i - 1) * r) + (i - 1) + 1 * ((m + 1) * r) +
            (m + 2 - i) + (1 + 2 * r) * (m + 2 - i) := by
      have : (i - 1) + (m + 2 - i) = m + 1 := by omega
      nlinarith
    have hpow :
        qVar ^ ((m + 1) * (r + 1) ^ 2 + (m + 2 - i) * (r + 1)) =
          qVar ^ ((m + 1) * r ^ 2 + (i - 1) * r) * qVar ^ (i - 1) *
            qVar ^ (1 * ((m + 1) * r)) * qVar ^ (m + 2 - i) *
            qVar ^ ((1 + 2 * r) * (m + 2 - i)) := by
      rw [hexp, pow_add, pow_add, pow_add, pow_add]
    rw [hpow]
    ring
  rw [alg_Srec_mid_full _ _ _ _ _ _ _ _ _ _ _ hq1 rfl, hq2, hx2]
  exact alg_Srec_mid _ _ _ _ _ _ _ _ _ _

private lemma andrewsS_rec :
    ∀ m : ℕ,
      (andrewsS m 1 = scaleX 1 (andrewsS m (m + 1))) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m + 1 →
        andrewsS m i - andrewsS m (i - 1) =
          C (qVar ^ (i - 1)) * xVar ^ (i - 1) * scaleX 1 (andrewsS m (m + 2 - i)))
  | 0 => by
      refine ⟨by simp [andrewsS], fun i hi2 hi1 => by omega⟩
  | m + 1 => by
      obtain ⟨ih1, ih2⟩ := andrewsS_rec m
      refine ⟨andrewsS_rec_one m ih1, fun i hi2 hi_le => ?_⟩
      by_cases hitop : i = m + 2
      · subst hitop
        exact andrewsS_rec_top m ih1
      · exact andrewsS_rec_mid m i hi2 (by omega) ih2

private lemma andrews_uniqueness {k : ℕ} (hk : 1 ≤ k) (F G : ℕ → BiSeries)
    (hF0 : ∀ i, 1 ≤ i → i ≤ k → PowerSeries.coeff 0 (F i) = 1)
    (hG0 : ∀ i, 1 ≤ i → i ≤ k → PowerSeries.coeff 0 (G i) = 1)
    (hF1 : F 1 = scaleX 1 (F k))
    (hG1 : G 1 = scaleX 1 (G k))
    (hF2 : ∀ i, 2 ≤ i → i ≤ k → F i - F (i - 1) = C (qVar ^ (i - 1)) * xVar ^ (i - 1) * scaleX 1 (F (k - i + 1)))
    (hG2 : ∀ i, 2 ≤ i → i ≤ k → G i - G (i - 1) = C (qVar ^ (i - 1)) * xVar ^ (i - 1) * scaleX 1 (G (k - i + 1))) :
    ∀ i, 1 ≤ i → i ≤ k → F i = G i := by
  have hcoeff : ∀ d : ℕ, ∀ i, 1 ≤ i → i ≤ k → PowerSeries.coeff d (F i) = PowerSeries.coeff d (G i) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        cases d with
        | zero =>
            intro i hi1 hik
            rw [hF0 i hi1 hik, hG0 i hi1 hik]
        | succ d =>
            have hstep : ∀ i, 2 ≤ i → i ≤ k →
                PowerSeries.coeff (d + 1) (F i - G i) = PowerSeries.coeff (d + 1) (F (i - 1) - G (i - 1)) := by
              intro i hi2 hik
              have hdiff : (F i - G i) - (F (i - 1) - G (i - 1)) =
                  C (qVar ^ (i - 1)) * xVar ^ (i - 1) *
                    scaleX 1 (F (k - i + 1) - G (k - i + 1)) := by
                rw [map_sub]
                calc
                  (F i - G i) - (F (i - 1) - G (i - 1))
                      = (F i - F (i - 1)) - (G i - G (i - 1)) := by ring
                  _ = C (qVar ^ (i - 1)) * xVar ^ (i - 1) * scaleX 1 (F (k - i + 1)) -
                        C (qVar ^ (i - 1)) * xVar ^ (i - 1) * scaleX 1 (G (k - i + 1)) := by
                        rw [hF2 i hi2 hik, hG2 i hi2 hik]
                  _ = _ := by ring
              have hzero : PowerSeries.coeff (d + 1) ((F i - G i) - (F (i - 1) - G (i - 1))) = 0 := by
                rw [hdiff, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
                split_ifs with hle
                · rw [coeff_scaleX, map_sub]
                  have hlt : d + 1 - (i - 1) < d + 1 := by omega
                  rw [ih _ hlt (k - i + 1) (by omega) (by omega), sub_self, mul_zero, mul_zero]
                · rw [mul_zero]
              rw [map_sub] at hzero
              exact sub_eq_zero.mp hzero
            have hall : ∀ i, 1 ≤ i → i ≤ k →
                PowerSeries.coeff (d + 1) (F i - G i) = PowerSeries.coeff (d + 1) (F 1 - G 1) := by
              intro i hi1 hik
              induction i with
              | zero => omega
              | succ i' ih_i =>
                  by_cases hi0 : i' = 0
                  · subst hi0; rfl
                  · rw [hstep (i' + 1) (by omega) hik, Nat.add_sub_cancel]
                    exact ih_i (by omega) (by omega)
            have h1k : PowerSeries.coeff (d + 1) (F 1 - G 1) =
                qVar ^ (d + 1) * PowerSeries.coeff (d + 1) (F k - G k) := by
              have h1eq : F 1 - G 1 = scaleX 1 (F k - G k) := by rw [map_sub, hF1, hG1]
              rw [h1eq, coeff_scaleX, one_mul]
            rw [hall k hk le_rfl] at h1k
            have hmul0 : (1 - qVar ^ (d + 1)) * PowerSeries.coeff (d + 1) (F 1 - G 1) = 0 := by
              rw [sub_mul, one_mul, ← h1k, sub_self]
            have h1zero := eq_zero_of_one_sub_qVar_pow_mul_eq_zero (Nat.succ_pos d) hmul0
            intro i hi1 hik
            have hiz := (hall i hi1 hik).trans h1zero
            rw [map_sub] at hiz
            exact sub_eq_zero.mp hiz
  intro i hi1 hik
  apply PowerSeries.ext
  intro d
  exact hcoeff d i hi1 hik

private lemma andrewsS_eq_andrewsH {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m + 1) :
    andrewsS m i = andrewsH (m + 1) i := by
  obtain ⟨hS1, hS2⟩ := andrewsS_rec m
  exact andrews_uniqueness (Nat.succ_pos m) (andrewsS m) (andrewsH (m + 1))
    (fun j _ _ => coeff_zero_andrewsS m j)
    (fun j hj1 _ => coeff_zero_andrewsH hj1)
    hS1 (andrewsH_one (Nat.succ_pos m))
    (fun j hj2 hjk => by
      simpa [show m + 1 - j + 1 = m + 2 - j by omega] using hS2 j hj2 hjk)
    (fun j hj2 hjk => andrewsH_sub (Nat.succ_pos m) hj2 hjk)
    i hi1 him

private lemma coeff_eval1_andrewsJ_eq_theta {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (N : ℕ) :
    ∀ n ≤ N,
      PowerSeries.coeff n (eval1 (andrewsJ k i)) =
        PowerSeries.coeff n
          (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (-1 : QSeries) ^ m.natAbs * qVar ^ jtpExp (2 * k + 1) i m) := by
  intro n hn
  rw [andrewsJ, coeff_eval1_sumBiSeries (hasLinearOrder_andrewsJTerm hk i) hn]
  have hevalTerm : ∀ t : ℕ,
      eval1 (andrewsJTerm k i t) =
        (-1 : QSeries) ^ t * qVar ^ jtpExp (2 * k + 1) i (t : ℤ) +
          (-1 : QSeries) ^ (t + 1) * qVar ^ jtpExp (2 * k + 1) i (-((t + 1 : ℕ) : ℤ)) := by
    intro t
    have hle : k * t ≤ (2 * k + 1) * tri t - i * t := by
      have := mul_le_odd_mul_tri hik t
      omega
    have hrearr :
        andrewsJTerm k i t =
          C ((-1 : QSeries) ^ t * invPochhammer t) * xqPoch t *
            (C (qVar ^ ((2 * k + 1) * tri t - i * t)) * xVar ^ (k * t)) *
            (1 - C (qVar ^ ((2 * t + 1) * i)) * xVar ^ i) := by
      unfold andrewsJTerm
      rw [show (-1 : BiSeries) ^ t = C ((-1 : QSeries) ^ t) by simp,
        map_mul (C : QSeries →+* BiSeries) (invPochhammer t),
        map_mul (C : QSeries →+* BiSeries) ((-1 : QSeries) ^ t)]
      exact alg_eval1_rearr _ _ _ _ _ _
    rw [hrearr]
    have ht1 : IsTriangular (C ((-1 : QSeries) ^ t * invPochhammer t)) := isTriangular_C _
    have ht2 : IsTriangular (xqPoch t) := isTriangular_xqPoch t
    have ht3 : IsTriangular (C (qVar ^ ((2 * k + 1) * tri t - i * t)) * xVar ^ (k * t)) :=
      isTriangular_C_qVar_pow_mul_xVar_pow hle
    have ht4 : IsTriangular (1 - C (qVar ^ ((2 * t + 1) * i)) * xVar ^ i) :=
      isTriangular_sub isTriangular_one (isTriangular_C_qVar_pow_mul_xVar_pow (by nlinarith))
    rw [eval1_mul (isTriangular_mul (isTriangular_mul ht1 ht2) ht3) ht4,
      eval1_mul (isTriangular_mul ht1 ht2) ht3, eval1_mul ht1 ht2,
      eval1_C, eval1_xqPoch, eval1_C_qVar_pow_mul_xVar_pow hle, eval1_sub, eval1_one,
      eval1_C_qVar_pow_mul_xVar_pow (by nlinarith)]
    have hcancel : (-1 : QSeries) ^ t * invPochhammer t * pochhammer t = (-1 : QSeries) ^ t := by
      rw [mul_assoc, invPochhammer_mul_pochhammer, mul_one]
    rw [hcancel]
    have hpos := jtpExp_ofNat (M := 2 * k + 1) hi1 (by omega) t
    have hneg := jtpExp_neg_succ (M := 2 * k + 1) hi1 (by omega) t
    have hexp_add : ((2 * k + 1) * tri t - i * t) + (2 * t + 1) * i =
        (2 * k + 1) * tri t + i * (t + 1) := by
      have : i * t ≤ (2 * k + 1) * tri t := by
        have := mul_le_odd_mul_tri hik t
        omega
      have : (2 * t + 1) * i = i * t + i * (t + 1) := by ring
      omega
    rw [hpos, hneg]
    calc
      (-1 : QSeries) ^ t * qVar ^ ((2 * k + 1) * tri t - i * t) *
          (1 - qVar ^ ((2 * t + 1) * i))
          = (-1 : QSeries) ^ t * qVar ^ ((2 * k + 1) * tri t - i * t) +
              (-1 : QSeries) ^ (t + 1) *
                (qVar ^ ((2 * k + 1) * tri t - i * t) * qVar ^ ((2 * t + 1) * i)) := by
            rw [pow_succ]; ring
      _ = _ := by rw [← pow_add, hexp_add]
  simp_rw [hevalTerm, map_add]
  rw [Finset.sum_add_distrib]
  -- Drop t = N from the second sum since its exponent > N ≥ n!
  rw [Finset.sum_range_succ (fun t => PowerSeries.coeff n ((-1 : QSeries) ^ (t + 1) *
    qVar ^ jtpExp (2 * k + 1) i (-((t + 1 : ℕ) : ℤ)))) N]
  have hlast : PowerSeries.coeff n ((-1 : QSeries) ^ (N + 1) *
      qVar ^ jtpExp (2 * k + 1) i (-((N + 1 : ℕ) : ℤ))) = 0 := by
    rw [mul_comm, coeff_qVar_pow_mul_of_lt]
    rw [jtpExp_neg_succ hi1 (by omega)]
    nlinarith
  rw [hlast, add_zero]
  -- Split Icc (-N) N into [0, N] and [-N, -1]
  have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      (Finset.range (N + 1)).image (fun t : ℕ => (t : ℤ)) ∪
        (Finset.range N).image (fun t : ℕ => -((t + 1 : ℕ) : ℤ)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt 0 m with hm0 | hm0
      · left; exact ⟨m.toNat, by omega, by omega⟩
      · right; exact ⟨((-m).toNat - 1), by omega, by omega⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> omega
  have hdisj : Disjoint
      ((Finset.range (N + 1)).image (fun t : ℕ => (t : ℤ)))
      ((Finset.range N).image (fun t : ℕ => -((t + 1 : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, hab⟩
    omega
  rw [hsplit, Finset.sum_union hdisj, map_add, map_sum, map_sum]
  rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_image (fun a _ b _ h => by omega)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => by simp)
    (Finset.sum_congr rfl fun t _ => by
      have habs : (-((t + 1 : ℕ) : ℤ)).natAbs = t + 1 := by omega
      rw [habs])

private lemma coeff_pochhammer_mul_eval1_andrewsS {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m + 1)
    (N : ℕ) :
    ∀ n ≤ N,
      PowerSeries.coeff n (pochhammer N * eval1 (andrewsS m i)) =
        PowerSeries.coeff n
          (qPoch (2 * (m + 1) + 1) N *
            ∏ t ∈ Finset.range N,
              (1 - qVar ^ ((2 * (m + 1) + 1) * t + i)) *
                (1 - qVar ^ ((2 * (m + 1) + 1) * (t + 1) - i))) := by
  intro n hn
  rw [andrewsS_eq_andrewsH hi1 him, andrewsH]
  have h1 : pochhammer N * eval1 (eulerE * andrewsJ (m + 1) i) =
      eval1 (scaleX N eulerE) * eval1 (andrewsJ (m + 1) i) := by
    rw [← eval1_xqPoch N, ← eval1_mul (isTriangular_xqPoch N)
        (isTriangular_mul isTriangular_eulerE (isTriangular_andrewsJ him)),
      ← mul_assoc, xqPoch_mul_eulerE N,
      eval1_mul (isTriangular_scaleX N isTriangular_eulerE) (isTriangular_andrewsJ him)]
  rw [h1, mul_comm (eval1 (scaleX N eulerE))]
  rw [coeff_mul_eq_of_coeff_le (fun d hd => coeff_eval1_scaleX_eulerE (le_trans hd hn)) _ n le_rfl,
    mul_one]
  rw [coeff_eval1_andrewsJ_eq_theta (Nat.succ_pos m) hi1 him N n hn]
  exact (jtp_coeff_eq_theta (M := 2 * (m + 1) + 1) hi1 (by omega) N n hn).symm

/-! ### Section 5: Connecting sumCoeff and productCoeff for a = 1 and a = 2 -/

private lemma case_a_eq_one {b r : ℕ} (hr : r ≤ (1 - 1) * (b - 1) / 2) :
    ∃ j : ℕ → ℕ,
      (∀ v < 1, 0 < j v) ∧
      (∑ v ∈ Finset.range 1, j v) = 1 + b ∧
      (∀ i, 0 ≤ characterExponent 1 b j i) ∧
      ∀ k, sumCoeff 1 b r k = productCoeff 1 b j k := by
  have hr0 : r = 0 := by simpa using hr
  subst hr0
  refine ⟨fun _ => 1 + b, ?_, ?_, ?_, ?_⟩
  · intro _ _; exact Nat.add_pos_left Nat.one_pos b
  · simp
  · intro i
    simp [characterExponent]
  · intro k
    have hce : ∀ i, characterExponent 1 b (fun _ => 1 + b) i = 0 := by
      intro i; simp [characterExponent]
    have hprod : productCoeff 1 b (fun _ => 1 + b) k = PowerSeries.coeff k 1 := by
      simp [productCoeff, hce]
    have hgaps : gaps 1 b = ∅ := by
      classical
      ext g
      rw [gaps, Finset.mem_filter, Finset.mem_range]
      simp only [Finset.notMem_empty, iff_false, not_and, not_not, InSemigroup]
      intro _
      exact ⟨g, 0, by ring⟩
    have hempty : IsEmpty (Gap 1 b) :=
      ⟨fun g => by simpa [hgaps] using g.2⟩
    have hsum : sumCoeff 1 b 0 k = PowerSeries.coeff k 1 := by
      classical
      unfold sumCoeff
      rw [Fintype.sum_unique]
      dsimp only
      have hcone : ∀ f : Gap 1 b → Fin (k + 1), InCone (fun g => (f g).val) :=
        fun _ g => isEmptyElim g
      have hdinv : ∀ f : Gap 1 b → Fin (k + 1), dinv (fun g => (f g).val) = 0 := by
        intro _; simp [dinv]
      have hsmall : ∀ f : Gap 1 b → Fin (k + 1), smallestGapSum (fun g => (f g).val) 0 = 0 := by
        intro _; simp [smallestGapSum]
      have hmult : ∀ f : Gap 1 b → Fin (k + 1), gapMultinomial (fun g => (f g).val) = 1 := by
        intro _; simp [gapMultinomial]
      rw [if_pos (hcone _), hdinv, hsmall, hmult, add_zero, pow_zero, one_mul]
    rw [hsum, hprod]

private lemma mem_gaps_two_iff (m g : ℕ) :
    g ∈ gaps 2 (2 * m + 1) ↔ g < 2 * m + 1 ∧ g % 2 = 1 := by
  classical
  rw [gaps, Finset.mem_filter, Finset.mem_range]
  simp only [InSemigroup]
  constructor
  · intro ⟨hlt, hnot⟩
    have hodd : g % 2 = 1 := by
      by_contra h
      have h0 : g % 2 = 0 := by omega
      exact hnot ⟨g / 2, 0, by omega⟩
    have hlt' : g < 2 * m + 1 := by
      by_contra hge
      have hsub_even : (g - (2 * m + 1)) % 2 = 0 := by omega
      exact hnot ⟨(g - (2 * m + 1)) / 2, 1, by omega⟩
    exact ⟨hlt', hodd⟩
  · intro ⟨hlt, hodd⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨u, v, huv⟩
    have hv0 : v = 0 := by
      by_contra hv
      have : 1 ≤ v := Nat.pos_of_ne_zero hv
      nlinarith
    subst hv0
    omega

private def gapEquiv (m : ℕ) : Fin m ≃ Gap 2 (2 * m + 1) where
  toFun t := ⟨2 * t.val + 1, (mem_gaps_two_iff m _).mpr ⟨by omega, by omega⟩⟩
  invFun g := ⟨g.val / 2, by have := (mem_gaps_two_iff m g.val).mp g.2; omega⟩
  left_inv t := by ext; simp; omega
  right_inv g := by
    ext
    have := (mem_gaps_two_iff m g.val).mp g.2
    simp; omega

private lemma inCone_two_iff {m : ℕ} (w : Fin m → ℕ) :
    InCone (fun g : Gap 2 (2 * m + 1) => w ((gapEquiv m).symm g)) ↔ Monotone w := by
  constructor
  · intro h t1 t2 hle
    have hg12 : (gapEquiv m t1).val ≤ (gapEquiv m t2).val := by simp [gapEquiv]; omega
    have hsemi : InSemigroup 2 (2 * m + 1) ((gapEquiv m t2).val - (gapEquiv m t1).val) := by
      refine ⟨t2.val - t1.val, 0, ?_⟩
      simp only [gapEquiv, Equiv.coe_fn_mk, mul_zero, add_zero]
      omega
    have := h (gapEquiv m t1) (gapEquiv m t2) hg12 hsemi
    simpa only [Equiv.symm_apply_apply] using this
  · intro h g1 g2 hle _
    apply h
    show ((gapEquiv m).symm g1).val ≤ ((gapEquiv m).symm g2).val
    simp only [gapEquiv, Equiv.coe_fn_symm_mk]
    omega

private lemma kernel_two_gaps (m : ℕ) (g h : Gap 2 (2 * m + 1)) :
    kernel 2 (2 * m + 1) ((h.val : ℤ) - g.val) = if h = g then 1 else 0 := by
  have hg := (mem_gaps_two_iff m g.val).mp g.2
  have hh := (mem_gaps_two_iff m h.val).mp h.2
  unfold kernel stepIndicator
  simp only [Nat.cast_ofNat]
  by_cases heq : h = g
  · subst heq
    have h1 : (0 : ℤ) ≤ (h.val : ℤ) - h.val := by omega
    have h2 : ¬ (0 : ℤ) ≤ (h.val : ℤ) - h.val - 2 := by omega
    have h3 : ¬ (0 : ℤ) ≤ (h.val : ℤ) - h.val - (2 * m + 1 : ℕ) := by omega
    have h4 : ¬ (0 : ℤ) ≤ (h.val : ℤ) - h.val - 2 - (2 * m + 1 : ℕ) := by omega
    rw [if_pos rfl, if_pos h1, if_neg h2, if_neg h3, if_neg h4]
    ring
  · rw [if_neg heq]
    have hne : h.val ≠ g.val := fun hval => heq (Subtype.ext hval)
    have h3 : ¬ (0 : ℤ) ≤ (h.val : ℤ) - g.val - (2 * m + 1 : ℕ) := by omega
    have h4 : ¬ (0 : ℤ) ≤ (h.val : ℤ) - g.val - 2 - (2 * m + 1 : ℕ) := by omega
    rw [if_neg h3, if_neg h4]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ¬ (0 : ℤ) ≤ (h.val : ℤ) - g.val := by omega
      have h2 : ¬ (0 : ℤ) ≤ (h.val : ℤ) - g.val - 2 := by omega
      rw [if_neg h1, if_neg h2]; ring
    · have h1 : (0 : ℤ) ≤ (h.val : ℤ) - g.val := by omega
      have h2 : (0 : ℤ) ≤ (h.val : ℤ) - g.val - 2 := by omega
      rw [if_pos h1, if_pos h2]; ring

private lemma dinv_two {m : ℕ} (w : Fin m → ℕ) :
    dinv (fun g : Gap 2 (2 * m + 1) => w ((gapEquiv m).symm g)) = ∑ t : Fin m, (w t) ^ 2 := by
  unfold dinv
  have hinner :
      ∑ g : Gap 2 (2 * m + 1), ∑ h : Gap 2 (2 * m + 1),
        kernel 2 (2 * m + 1) ((h.val : ℤ) - g.val) *
          (w ((gapEquiv m).symm g) : ℤ) * (w ((gapEquiv m).symm h) : ℤ) =
      ((∑ t : Fin m, (w t) ^ 2 : ℕ) : ℤ) := by
    have h1 : ∀ g : Gap 2 (2 * m + 1),
        ∑ h : Gap 2 (2 * m + 1),
          kernel 2 (2 * m + 1) ((h.val : ℤ) - g.val) *
            (w ((gapEquiv m).symm g) : ℤ) * (w ((gapEquiv m).symm h) : ℤ) =
        ((w ((gapEquiv m).symm g) ^ 2 : ℕ) : ℤ) := by
      intro g
      rw [Finset.sum_eq_single g]
      · rw [kernel_two_gaps, if_pos rfl]
        push_cast; ring
      · intro h _ hne
        rw [kernel_two_gaps, if_neg hne]
        ring
      · intro h; exact absurd (Finset.mem_univ g) h
    simp_rw [h1]
    rw [Fintype.sum_equiv (gapEquiv m).symm _ (fun t => ((w t ^ 2 : ℕ) : ℤ))
      (fun _ => rfl)]
    push_cast
    rfl
  rw [hinner, Int.toNat_natCast]

private lemma smallestGapSum_two {m : ℕ} (w : Fin m → ℕ) (r : ℕ) :
    smallestGapSum (fun g : Gap 2 (2 * m + 1) => w ((gapEquiv m).symm g)) r =
      ∑ t : Fin m, if t.val < r then w t else 0 := by
  unfold smallestGapSum
  refine Fintype.sum_equiv (gapEquiv m).symm _ _ fun g => ?_
  set t := (gapEquiv m).symm g
  have hcard : ((gaps 2 (2 * m + 1)).filter fun h => h < g.val).card = t.val := by
    have hfilt : (gaps 2 (2 * m + 1)).filter (fun h => h < g.val) =
        (Finset.range t.val).image (fun u => 2 * u + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_gaps_two_iff]
      have hg := (mem_gaps_two_iff m g.val).mp g.2
      have htval : t.val = g.val / 2 := rfl
      constructor
      · intro ⟨⟨_, hodd⟩, hlt⟩
        exact ⟨x / 2, by omega, by omega⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  rw [hcard]

private def monoInvPoch {m : ℕ} (w : Fin m → ℕ) : QSeries :=
  ∏ t : Fin m, invPochhammer (w t - if h : t.val = 0 then 0 else w ⟨t.val - 1, by omega⟩)

private lemma gapMultinomial_two {m : ℕ} (w : Fin m → ℕ) :
    gapMultinomial (fun g : Gap 2 (2 * m + 1) => w ((gapEquiv m).symm g)) = monoInvPoch w := by
  unfold gapMultinomial monoInvPoch
  refine (Fintype.prod_equiv (gapEquiv m) _ _ fun t => ?_).symm
  simp only [Equiv.symm_apply_apply]
  have hi_val : ((gapEquiv m t).val : ℤ) = (2 * t.val + 1 : ℕ) := rfl
  have h1 : valueAt (fun g : Gap 2 (2 * m + 1) => w ((gapEquiv m).symm g))
      (((gapEquiv m t).val : ℤ) - (2 : ℕ) - (2 * m + 1 : ℕ)) = 0 := by
    unfold valueAt
    rw [dif_neg]
    intro h
    have := h.1
    rw [hi_val] at this
    omega
  have h2 : valueAt (fun g : Gap 2 (2 * m + 1) => w ((gapEquiv m).symm g))
      (((gapEquiv m t).val : ℤ) - (2 * m + 1 : ℕ)) = 0 := by
    unfold valueAt
    rw [dif_neg]
    intro h
    have := h.1
    rw [hi_val] at this
    omega
  have h3 : valueAt (fun g : Gap 2 (2 * m + 1) => w ((gapEquiv m).symm g))
      (((gapEquiv m t).val : ℤ) - (2 : ℕ)) =
      if h : t.val = 0 then 0 else w ⟨t.val - 1, by omega⟩ := by
    by_cases ht0 : t.val = 0
    · rw [dif_pos ht0]
      unfold valueAt
      rw [dif_neg]
      intro h
      have := h.1
      rw [hi_val, ht0] at this
      omega
    · rw [dif_neg ht0]
      unfold valueAt
      have hcond : 0 ≤ ((gapEquiv m t).val : ℤ) - (2 : ℕ) ∧
          (((gapEquiv m t).val : ℤ) - (2 : ℕ)).toNat ∈ gaps 2 (2 * m + 1) := by
        rw [hi_val, mem_gaps_two_iff]
        omega
      rw [dif_pos hcond]
      dsimp only
      congr 1
      apply Fin.ext
      simp only [gapEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      omega
  rw [h1, h2, h3, Nat.sub_zero]
  symm
  rw [mul_right_comm, pochhammer_mul_invPochhammer, one_mul]

private def monoSumAtDeg (m r d : ℕ) : QSeries :=
  ∑ w : Fin m → Fin (d + 1),
    if Monotone (fun t => (w t).val) ∧ (∑ t : Fin m, (w t).val) = d then
      qVar ^ ((∑ t : Fin m, (w t).val ^ 2) + ∑ t : Fin m, if t.val < r then (w t).val else 0) *
        monoInvPoch (fun t => (w t).val)
    else 0

private lemma coeff_andrewsS_eq_monoSumAtDeg :
    ∀ (m r d : ℕ), r ≤ m →
      PowerSeries.coeff d (andrewsS m (m + 1 - r)) = monoSumAtDeg m r d
  | 0, r, d, hr => by
      have hr0 : r = 0 := by omega
      subst hr0
      unfold andrewsS monoSumAtDeg monoInvPoch
      rw [Fintype.sum_unique, PowerSeries.coeff_one]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, add_zero, pow_zero,
        one_mul]
      by_cases hd0 : d = 0
      · subst hd0
        rw [if_pos rfl, if_pos ⟨fun t => Fin.elim0 t, rfl⟩]
      · rw [if_neg hd0, if_neg (fun h => hd0 h.2.symm)]
  | m + 1, r, d, hr => by
      rw [andrewsS, coeff_sumBiSeries]
      have hmin : min (m + 2 - r) (m + 1) = m + 1 - (r - 1) := by omega
      have hsub_r : m + 2 - (m + 2 - r) = r := by omega
      have hLHS :
          ∑ c ∈ Finset.range (d + 1),
            PowerSeries.coeff d
              (C (qVar ^ ((m + 1) * c ^ 2 + (m + 2 - (m + 2 - r)) * c) * invPochhammer c) *
                xVar ^ ((m + 1) * c) *
                scaleX (2 * c) (andrewsS m (min (m + 2 - r) (m + 1)))) =
          ∑ c ∈ Finset.range (d + 1),
            if (m + 1) * c ≤ d then
              qVar ^ ((m + 1) * c ^ 2 + r * c + 2 * c * (d - (m + 1) * c)) *
                invPochhammer c * monoSumAtDeg m (r - 1) (d - (m + 1) * c)
            else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hmin, hsub_r, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · rw [coeff_scaleX, coeff_andrewsS_eq_monoSumAtDeg m (r - 1) (d - (m + 1) * c) (by omega)]
          rw [pow_add]
          ring
        · rw [mul_zero]
      rw [hLHS]
      -- Expand monoSumAtDeg (m + 1) r d by partitioning according to c = (w 0).val
      unfold monoSumAtDeg
      have hpart :
          ∑ w : Fin (m + 1) → Fin (d + 1),
            (if Monotone (fun t => (w t).val) ∧ (∑ t : Fin (m + 1), (w t).val) = d then
              qVar ^ ((∑ t : Fin (m + 1), (w t).val ^ 2) +
                ∑ t : Fin (m + 1), if t.val < r then (w t).val else 0) *
                monoInvPoch (fun t => (w t).val)
            else 0) =
          ∑ c ∈ Finset.range (d + 1),
            ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Fin (d + 1) => (w 0).val = c),
              if Monotone (fun t => (w t).val) ∧ (∑ t : Fin (m + 1), (w t).val) = d then
                qVar ^ ((∑ t : Fin (m + 1), (w t).val ^ 2) +
                  ∑ t : Fin (m + 1), if t.val < r then (w t).val else 0) *
                  monoInvPoch (fun t => (w t).val)
              else 0 := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun w _ => Finset.mem_range.mpr (w 0).isLt) _
      rw [hpart]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_range] at hc
      split_ifs with hle
      · rw [Finset.mul_sum]
        set d' := d - (m + 1) * c
        have hmc : (m + 1) * c = m * c + c := by ring
        let goodW' : Finset (Fin m → Fin (d' + 1)) :=
          Finset.univ.filter fun w' => Monotone (fun t => (w' t).val) ∧ (∑ t, (w' t).val) = d'
        let goodW : Finset (Fin (m + 1) → Fin (d + 1)) :=
          (Finset.univ.filter fun w : Fin (m + 1) → Fin (d + 1) => (w 0).val = c).filter
            fun w => Monotone (fun t => (w t).val) ∧ (∑ t, (w t).val) = d
        let mkW : (Fin m → Fin (d' + 1)) → (Fin (m + 1) → Fin (d + 1)) := fun w' =>
          Fin.cons (⟨c, hc⟩ : Fin (d + 1)) fun t =>
            (⟨(w' t).val + c, by have := (w' t).isLt; omega⟩ : Fin (d + 1))
        have hLfilt :
            ∑ w' : Fin m → Fin (d' + 1),
              qVar ^ ((m + 1) * c ^ 2 + r * c + 2 * c * d') * invPochhammer c *
                (if Monotone (fun t => (w' t).val) ∧ (∑ t : Fin m, (w' t).val) = d' then
                  qVar ^ ((∑ t : Fin m, (w' t).val ^ 2) +
                    ∑ t : Fin m, if t.val < r - 1 then (w' t).val else 0) *
                    monoInvPoch (fun t => (w' t).val)
                else 0) =
            ∑ w' ∈ goodW',
              qVar ^ ((m + 1) * c ^ 2 + r * c + 2 * c * d') * invPochhammer c *
                (qVar ^ ((∑ t : Fin m, (w' t).val ^ 2) +
                  ∑ t : Fin m, if t.val < r - 1 then (w' t).val else 0) *
                  monoInvPoch (fun t => (w' t).val)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w' _ => ?_
          split_ifs <;> simp
        have hRfilt :
            ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Fin (d + 1) => (w 0).val = c),
              (if Monotone (fun t => (w t).val) ∧ (∑ t : Fin (m + 1), (w t).val) = d then
                qVar ^ ((∑ t : Fin (m + 1), (w t).val ^ 2) +
                  ∑ t : Fin (m + 1), if t.val < r then (w t).val else 0) *
                  monoInvPoch (fun t => (w t).val)
              else 0) =
            ∑ w ∈ goodW,
              qVar ^ ((∑ t : Fin (m + 1), (w t).val ^ 2) +
                ∑ t : Fin (m + 1), if t.val < r then (w t).val else 0) *
                monoInvPoch (fun t => (w t).val) :=
          (Finset.sum_filter _ _).symm
        rw [hLfilt, hRfilt]
        refine Finset.sum_nbij' mkW
          (fun w t => if hmem : w ∈ goodW then
            ⟨(w t.succ).val - c, by
              simp only [goodW, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              have hle_all : ∀ s : Fin m, c ≤ (w s.succ).val := by
                intro s
                rw [← hmem.1]
                exact hmem.2.1 (Fin.zero_le s.succ)
              have hsum_w : (∑ s : Fin m, ((w s.succ).val - c)) = d' := by
                have htot : (∑ t : Fin (m + 1), (w t).val) =
                    c + ∑ s : Fin m, ((w s.succ).val - c + c) := by
                  rw [Fin.sum_univ_succ, hmem.1]
                  congr 1
                  refine Finset.sum_congr rfl fun s _ => (Nat.sub_add_cancel (hle_all s)).symm
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, hmem.2.2] at htot
                omega
              have hle_t : (w t.succ).val - c ≤ d' := by
                rw [← hsum_w]
                exact Finset.single_le_sum (f := fun s : Fin m => (w s.succ).val - c)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
              omega⟩
          else ⟨0, Nat.succ_pos d'⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro w' hw'
          simp only [goodW', goodW, Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
          refine ⟨by simp [mkW], ?_, ?_⟩
          · intro t1 t2 ht12
            revert ht12
            refine Fin.cases ?_ (fun s1 => ?_) t1 <;> refine Fin.cases ?_ (fun s2 => ?_) t2
            · intro _; exact le_rfl
            · intro _; simp [mkW]
            · intro h; exact absurd h (by simp)
            · intro h
              simp only [mkW, Fin.cons_succ]
              have hs : s1 ≤ s2 := Fin.succ_le_succ_iff.mp h
              exact Nat.add_le_add_right (hw'.1 hs) c
          · rw [Fin.sum_univ_succ]
            simp only [mkW, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, hw'.2]
            omega
        · intro w hw
          have hw' : w ∈ goodW := hw
          simp only [dif_pos hw']
          simp only [goodW', goodW, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hle_all : ∀ s : Fin m, c ≤ (w s.succ).val := by
            intro s; rw [← hw.1]; exact hw.2.1 (Fin.zero_le s.succ)
          refine ⟨?_, ?_⟩
          · intro s1 s2 hs
            exact Nat.sub_le_sub_right (hw.2.1 (Fin.succ_le_succ_iff.mpr hs)) c
          · have htot : (∑ t : Fin (m + 1), (w t).val) =
                c + ∑ s : Fin m, ((w s.succ).val - c + c) := by
              rw [Fin.sum_univ_succ, hw.1]
              congr 1
              refine Finset.sum_congr rfl fun s _ => (Nat.sub_add_cancel (hle_all s)).symm
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, hw.2.2] at htot
            omega
        · intro w' hw'
          have hmem : mkW w' ∈ goodW := by
            simp only [goodW', goodW, Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
            refine ⟨by simp [mkW], ?_, ?_⟩
            · intro t1 t2 ht12
              revert ht12
              refine Fin.cases ?_ (fun s1 => ?_) t1 <;> refine Fin.cases ?_ (fun s2 => ?_) t2
              · intro _; exact le_rfl
              · intro _; simp [mkW]
              · intro h; exact absurd h (by simp)
              · intro h
                simp only [mkW, Fin.cons_succ]
                exact Nat.add_le_add_right (hw'.1 (Fin.succ_le_succ_iff.mp h)) c
            · rw [Fin.sum_univ_succ]
              simp only [mkW, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, smul_eq_mul, hw'.2]
              omega
          ext t
          simp [dif_pos hmem, mkW, Fin.cons_succ]
        · intro w hw
          have hw_mem : w ∈ goodW := hw
          simp only [goodW, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          ext t
          refine Fin.cases ?_ (fun s => ?_) t
          · simp [mkW, hw.1]
          · simp only [mkW, Fin.cons_succ, dif_pos hw_mem]
            have hle_s : c ≤ (w s.succ).val := by rw [← hw.1]; exact hw.2.1 (Fin.zero_le s.succ)
            exact Nat.sub_add_cancel hle_s
        · intro w' hw'
          simp only [goodW', Finset.mem_filter, Finset.mem_univ, true_and] at hw'
          have hsq :
              (∑ t : Fin (m + 1), (mkW w' t).val ^ 2) =
                (m + 1) * c ^ 2 + 2 * c * d' + ∑ s : Fin m, (w' s).val ^ 2 := by
            rw [Fin.sum_univ_succ]
            simp only [mkW, Fin.cons_zero, Fin.cons_succ, add_sq, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have hmid : (∑ s : Fin m, 2 * (w' s).val * c) = 2 * c * d' := by
              calc
                (∑ s : Fin m, 2 * (w' s).val * c) = 2 * c * ∑ s : Fin m, (w' s).val := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ => by ring
                _ = 2 * c * d' := by rw [hw'.2]
            rw [hmid]
            ring
          have hlin :
              (∑ t : Fin (m + 1), if t.val < r then (mkW w' t).val else 0) =
                r * c + ∑ s : Fin m, if s.val < r - 1 then (w' s).val else 0 := by
            rw [Fin.sum_univ_succ]
            simp only [mkW, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
            cases r with
            | zero => simp
            | succ r' =>
                rw [if_pos (Nat.succ_pos r'), Nat.add_sub_cancel]
                have hsplit :
                    (∑ s : Fin m, if s.val + 1 < r' + 1 then (w' s).val + c else 0) =
                      (∑ s : Fin m, if s.val < r' then (w' s).val else 0) +
                        ∑ s : Fin m, if s.val < r' then c else 0 := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  by_cases hs : s.val < r'
                  · rw [if_pos (by omega), if_pos hs, if_pos hs]
                  · rw [if_neg (by omega), if_neg hs, if_neg hs, add_zero]
                rw [hsplit]
                have hcnt : (∑ s : Fin m, if s.val < r' then c else 0) = r' * c := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                  congr 1
                  have hcard : (Finset.univ.filter (fun s : Fin m => s.val < r')).card = r' := by
                    have hsub : Finset.univ.filter (fun s : Fin m => s.val < r') =
                        (Finset.range r').attach.image (fun x => ⟨x.val, by have := Finset.mem_range.mp x.2; omega⟩) := by
                      ext s
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                        Finset.mem_attach, Subtype.exists, Finset.mem_range]
                      constructor
                      · intro hs
                        exact ⟨s.val, hs, rfl⟩
                      · rintro ⟨a, ha, hEq⟩
                        have : s.val = a := by simpa using congrArg Fin.val hEq.symm
                        omega
                    rw [hsub, Finset.card_image_of_injective _ (fun a b h => by
                      ext; simpa using congrArg Fin.val h), Finset.card_attach, Finset.card_range]
                  exact hcard
                rw [hcnt]
                ring
          have hpoch :
              monoInvPoch (fun t : Fin (m + 1) => (mkW w' t).val) =
              invPochhammer c * monoInvPoch (fun s : Fin m => (w' s).val) := by
            unfold monoInvPoch
            rw [Fin.prod_univ_succ]
            simp only [mkW, Fin.cons_zero, Fin.val_zero, ↓reduceDIte, Nat.sub_zero]
            congr 1
            refine Finset.prod_congr rfl fun s _ => ?_
            simp only [Fin.cons_succ, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceDIte, Nat.add_sub_cancel]
            by_cases hs0 : s.val = 0
            · rw [dif_pos hs0, Nat.sub_zero]
              have hz : (⟨s.val, by omega⟩ : Fin (m + 1)) = 0 := by ext; exact hs0
              rw [hz, Fin.cons_zero, Nat.add_sub_cancel]
            · rw [dif_neg hs0]
              have hsucc : (⟨s.val, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨s.val - 1, by omega⟩ := by
                ext; simp; omega
              rw [hsucc, Fin.cons_succ, Nat.add_sub_add_right]
          rw [hsq, hlin, hpoch]
          have hexp :
              ((m + 1) * c ^ 2 + r * c + 2 * c * d') +
                ((∑ s : Fin m, (w' s).val ^ 2) +
                  ∑ s : Fin m, if s.val < r - 1 then (w' s).val else 0) =
              ((m + 1) * c ^ 2 + 2 * c * d' + ∑ s : Fin m, (w' s).val ^ 2) +
                (r * c + ∑ s : Fin m, if s.val < r - 1 then (w' s).val else 0) := by ring
          calc
            qVar ^ ((m + 1) * c ^ 2 + r * c + 2 * c * d') * invPochhammer c *
                (qVar ^ ((∑ s : Fin m, (w' s).val ^ 2) +
                  ∑ s : Fin m, if s.val < r - 1 then (w' s).val else 0) *
                  monoInvPoch (fun s : Fin m => (w' s).val))
                = (qVar ^ ((m + 1) * c ^ 2 + r * c + 2 * c * d') *
                    qVar ^ ((∑ s : Fin m, (w' s).val ^ 2) +
                      ∑ s : Fin m, if s.val < r - 1 then (w' s).val else 0)) *
                    (invPochhammer c * monoInvPoch (fun s : Fin m => (w' s).val)) := by ring
            _ = _ := by rw [← pow_add, hexp]
      · -- (m + 1) * c > d: no monotone w with w 0 = c can have sum d!
        symm
        refine Finset.sum_eq_zero fun w hw => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [if_neg]
        rintro ⟨hmono, hsum⟩
        have hge : (m + 1) * c ≤ ∑ t : Fin (m + 1), (w t).val := by
          calc
            (m + 1) * c = ∑ _t : Fin (m + 1), c := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ t : Fin (m + 1), (w t).val := by
              refine Finset.sum_le_sum fun t _ => ?_
              rw [← hw]
              exact hmono (Fin.zero_le t)
        omega

private lemma sumCoeff_two_eq_eval1_andrewsS {m r : ℕ} (hr : r ≤ m) (n : ℕ) :
    sumCoeff 2 (2 * m + 1) r n = PowerSeries.coeff n (eval1 (andrewsS m (m + 1 - r))) := by
  classical
  unfold sumCoeff
  have h1 :
      (∑ assignment : Gap 2 (2 * m + 1) → Fin (n + 1),
        let v := fun g => (assignment g).val
        if InCone v then
          PowerSeries.coeff n (qVar ^ (dinv v + smallestGapSum v r) * gapMultinomial v)
        else 0) =
      ∑ w : Fin m → Fin (n + 1),
        if Monotone (fun t => (w t).val) then
          PowerSeries.coeff n
            (qVar ^ ((∑ t : Fin m, (w t).val ^ 2) +
              ∑ t : Fin m, if t.val < r then (w t).val else 0) *
              monoInvPoch (fun t => (w t).val))
        else 0 := by
    refine (Fintype.sum_equiv (Equiv.arrowCongr (gapEquiv m) (Equiv.refl (Fin (n + 1)))) _ _ ?_).symm
    intro w
    have hv : (fun g : Gap 2 (2 * m + 1) =>
        ((Equiv.arrowCongr (gapEquiv m) (Equiv.refl (Fin (n + 1))) w) g).val) =
      (fun g => (w ((gapEquiv m).symm g)).val) := rfl
    dsimp only
    rw [hv, inCone_two_iff (fun t => (w t).val), dinv_two (fun t => (w t).val),
      smallestGapSum_two (fun t => (w t).val) r, gapMultinomial_two (fun t => (w t).val)]
    by_cases hM : Monotone (fun t => (w t).val) <;> simp [hM]
  rw [h1, coeff_eval1]
  simp_rw [coeff_andrewsS_eq_monoSumAtDeg m r _ hr]
  -- Drop w with ∑ w > n (since ∑ w^2 ≥ ∑ w > n)
  have hdrop :
      (∑ w : Fin m → Fin (n + 1),
        if Monotone (fun t => (w t).val) then
          PowerSeries.coeff n
            (qVar ^ ((∑ t : Fin m, (w t).val ^ 2) +
              ∑ t : Fin m, if t.val < r then (w t).val else 0) *
              monoInvPoch (fun t => (w t).val))
        else 0) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin (n + 1) => (∑ t, (w t).val) ≤ n),
        if Monotone (fun t => (w t).val) then
          PowerSeries.coeff n
            (qVar ^ ((∑ t : Fin m, (w t).val ^ 2) +
              ∑ t : Fin m, if t.val < r then (w t).val else 0) *
              monoInvPoch (fun t => (w t).val))
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    split_ifs with hmono
    · refine coeff_qVar_pow_mul_of_lt ?_
      have hsq_ge : (∑ t : Fin m, (w t).val) ≤ ∑ t : Fin m, (w t).val ^ 2 := by
        refine Finset.sum_le_sum fun t _ => ?_
        have : (w t).val ≤ (w t).val * (w t).val := Nat.le_mul_self _
        simpa [sq] using this
      omega
    · rfl
  rw [hdrop]
  -- Partition by d = ∑ w ∈ Finset.range (n + 1)
  have hfib :
      (∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin (n + 1) => (∑ t, (w t).val) ≤ n),
        if Monotone (fun t => (w t).val) then
          PowerSeries.coeff n
            (qVar ^ ((∑ t : Fin m, (w t).val ^ 2) +
              ∑ t : Fin m, if t.val < r then (w t).val else 0) *
              monoInvPoch (fun t => (w t).val))
        else 0) =
      ∑ d ∈ Finset.range (n + 1),
        ∑ w ∈ (Finset.univ.filter (fun w : Fin m → Fin (n + 1) => (∑ t, (w t).val) ≤ n)).filter
          (fun w => (∑ t, (w t).val) = d),
          if Monotone (fun t => (w t).val) then
            PowerSeries.coeff n
              (qVar ^ ((∑ t : Fin m, (w t).val ^ 2) +
                ∑ t : Fin m, if t.val < r then (w t).val else 0) *
                monoInvPoch (fun t => (w t).val))
          else 0 := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_range.mpr (by omega)
  rw [hfib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  unfold monoSumAtDeg
  rw [map_sum]
  let S_n := (Finset.univ.filter (fun w : Fin m → Fin (n + 1) => (∑ t, (w t).val) ≤ n)).filter
    (fun w => (∑ t, (w t).val) = d)
  let T_d := Finset.univ.filter (fun w : Fin m → Fin (d + 1) => (∑ t, (w t).val) = d)
  have hR_filt :
      (∑ w : Fin m → Fin (d + 1),
        PowerSeries.coeff n
          (if Monotone (fun t => (w t).val) ∧ (∑ t : Fin m, (w t).val) = d then
            qVar ^ ((∑ t : Fin m, (w t).val ^ 2) +
              ∑ t : Fin m, if t.val < r then (w t).val else 0) *
              monoInvPoch (fun t => (w t).val)
          else 0)) =
      ∑ w ∈ T_d,
        if Monotone (fun t => (w t).val) then
          PowerSeries.coeff n
            (qVar ^ ((∑ t : Fin m, (w t).val ^ 2) +
              ∑ t : Fin m, if t.val < r then (w t).val else 0) *
              monoInvPoch (fun t => (w t).val))
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hsum : (∑ t : Fin m, (w t).val) = d
    · rw [if_pos hsum]
      by_cases hmono : Monotone (fun t => (w t).val)
      · rw [if_pos ⟨hmono, hsum⟩, if_pos hmono]
      · rw [if_neg (fun h => hmono h.1), if_neg hmono, map_zero]
    · rw [if_neg hsum, if_neg (fun h => hsum h.2), map_zero]
  rw [hR_filt]
  refine Finset.sum_nbij'
    (fun w t => if hw : w ∈ S_n then
      ⟨(w t).val, by
        simp only [S_n, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have : (w t).val ≤ d := by
          rw [← hw.2]
          exact Finset.single_le_sum (f := fun s : Fin m => (w s).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        omega⟩
    else ⟨0, Nat.succ_pos d⟩)
    (fun w t => ⟨(w t).val, by omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro w hw
    have hw_mem : w ∈ S_n := hw
    simp only [dif_pos hw_mem]
    simp only [T_d, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2
  · intro w hw
    simp only [T_d, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨by omega, hw⟩
  · intro w hw
    have hw_mem : w ∈ S_n := hw
    ext t
    simp [dif_pos hw_mem]
  · intro w hw
    have hmem : (fun t : Fin m => (⟨(w t).val, by omega⟩ : Fin (n + 1))) ∈ S_n := by
      simp only [S_n, T_d, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨by omega, hw⟩
    ext t
    simp [dif_pos hmem]
  · intro w hw
    have hw_mem : w ∈ S_n := hw
    simp only [dif_pos hw_mem]

private lemma characterExponent_two {m s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ m + 1) (i : ℕ) :
    characterExponent 2 (2 * m + 1)
      (fun v => if v % 2 = 0 then s else (2 * (m + 1) + 1) - s) i =
      if i % (2 * (m + 1) + 1) = 0 ∨ i % (2 * (m + 1) + 1) = s ∨
          i % (2 * (m + 1) + 1) = (2 * (m + 1) + 1) - s then 0 else 1 := by
  set M := 2 * (m + 1) + 1
  set j : ℕ → ℕ := fun v => if v % 2 = 0 then s else M - s
  have h2b : 2 + (2 * m + 1) = M := by omega
  unfold characterExponent
  rw [h2b]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hrange : Finset.range 2 = {0, 1} := by decide
  rw [hIco, hrange]
  have hprod : ({1} : Finset ℕ) ×ˢ ({0, 1} : Finset ℕ) = {(1, 0), (1, 1)} := by decide
  rw [hprod]
  dsimp only
  have hj0 : (∑ h ∈ Finset.range 1, j ((0 + h) % 2)) % M = s := by
    simp [j]
    exact Nat.mod_eq_of_lt (by omega)
  have hj1 : (∑ h ∈ Finset.range 1, j ((1 + h) % 2)) % M = M - s := by
    simp [j]
    exact Nat.mod_eq_of_lt (by omega)
  have hne_s : s ≠ M - s := by omega
  have hne01 : s ≠ 0 := by omega
  have hne02 : M - s ≠ 0 := by omega
  have hne_pair : ((1 : ℕ), (0 : ℕ)) ≠ (1, 1) := by decide
  have hdvd : M ∣ i ↔ i % M = 0 := Nat.dvd_iff_mod_eq_zero
  by_cases h0 : i % M = 0
  · rw [if_pos (hdvd.mpr h0), if_pos (Or.inl h0)]
    have hfilt : (({(1, 0), (1, 1)} : Finset (ℕ × ℕ)).filter fun x =>
        (∑ h ∈ Finset.range x.1, j ((x.2 + h) % 2)) % M = i % M) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl)
      · rw [hj0, h0]; exact hne01
      · rw [hj1, h0]; exact hne02
    rw [hfilt]; norm_num
  · rw [if_neg (mt hdvd.mp h0)]
    by_cases hs : i % M = s
    · rw [if_pos (Or.inr (Or.inl hs))]
      have hfilt : (({(1, 0), (1, 1)} : Finset (ℕ × ℕ)).filter fun x =>
          (∑ h ∈ Finset.range x.1, j ((x.2 + h) % 2)) % M = i % M) = {(1, 0)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · rw [hj1, hs] at hx; exact absurd hx.symm hne_s
        · rintro rfl
          exact ⟨Or.inl rfl, by rw [hj0, hs]⟩
      rw [hfilt]; norm_num
    · by_cases hms : i % M = M - s
      · rw [if_pos (Or.inr (Or.inr hms))]
        have hfilt : (({(1, 0), (1, 1)} : Finset (ℕ × ℕ)).filter fun x =>
            (∑ h ∈ Finset.range x.1, j ((x.2 + h) % 2)) % M = i % M) = {(1, 1)} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rw [hj0, hms] at hx; exact absurd hx hne_s
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, by rw [hj1, hms]⟩
        rw [hfilt]; norm_num
      · rw [if_neg (by tauto)]
        have hfilt : (({(1, 0), (1, 1)} : Finset (ℕ × ℕ)).filter fun x =>
            (∑ h ∈ Finset.range x.1, j ((x.2 + h) % 2)) % M = i % M) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro (rfl | rfl)
          · rw [hj0]; exact Ne.symm hs
          · rw [hj1]; exact Ne.symm hms
        rw [hfilt]; norm_num

private lemma jtp_prod_coeff_eq_filtered_poch {M s : ℕ} (hs1 : 1 ≤ s) (h2s : 2 * s < M) (N : ℕ) :
    ∀ n ≤ N,
      PowerSeries.coeff n
        (qPoch M N *
          ∏ t ∈ Finset.range N, (1 - qVar ^ (M * t + s)) * (1 - qVar ^ (M * (t + 1) - s))) =
      PowerSeries.coeff n
        (∏ e ∈ (Finset.Icc 1 N).filter (fun e => e % M = 0 ∨ e % M = s ∨ e % M = M - s),
          (1 - qVar ^ e)) := by
  intro n hn
  let S0 : Finset ℕ := (Finset.range N).image fun t => M * (t + 1)
  let S1 : Finset ℕ := (Finset.range N).image fun t => M * t + s
  let S2 : Finset ℕ := (Finset.range N).image fun t => M * (t + 1) - s
  have hM : 0 < M := by omega
  have hmod0 : ∀ e ∈ S0, e % M = 0 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
    exact Nat.mul_mod_right M (t + 1)
  have hmod1 : ∀ e ∈ S1, e % M = s := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : ∀ e ∈ S2, e % M = M - s := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
    have : M * (t + 1) - s = M * t + (M - s) := by rw [Nat.mul_add, mul_one]; omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    have := hmod0 e he0
    have := hmod1 e he1
    omega
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro e he01 he2
    have h2 := hmod2 e he2
    rcases Finset.mem_union.mp he01 with he0 | he1
    · have := hmod0 e he0; omega
    · have := hmod1 e he1; omega
  have hprod_eq :
      qPoch M N *
          ∏ t ∈ Finset.range N, (1 - qVar ^ (M * t + s)) * (1 - qVar ^ (M * (t + 1) - s)) =
        ∏ e ∈ S0 ∪ S1 ∪ S2, (1 - qVar ^ e) := by
    rw [Finset.prod_union hdisj012, Finset.prod_union hdisj01, Finset.prod_mul_distrib,
      ← mul_assoc]
    congr 1
    · congr 1
      · unfold qPoch
        rw [Finset.prod_image (fun a _ b _ h => by
          have := mul_left_cancel₀ (Nat.ne_of_gt hM) h; omega)]
      · rw [Finset.prod_image (fun a _ b _ h => by
          have : M * a = M * b := by omega
          exact mul_left_cancel₀ (Nat.ne_of_gt hM) this)]
    · rw [Finset.prod_image (fun a _ b _ h => by
        have h1 : M * (a + 1) - s + s = M * (a + 1) := Nat.sub_add_cancel (by nlinarith)
        have h2 : M * (b + 1) - s + s = M * (b + 1) := Nat.sub_add_cancel (by nlinarith)
        have : M * (a + 1) = M * (b + 1) := by omega
        have := mul_left_cancel₀ (Nat.ne_of_gt hM) this
        omega)]
  rw [hprod_eq]
  rw [← Finset.prod_filter_mul_prod_filter_not (S0 ∪ S1 ∪ S2) (fun e => e ≤ N)]
  have hbig : ∀ d ≤ N,
      PowerSeries.coeff d (∏ e ∈ (S0 ∪ S1 ∪ S2).filter (fun e => ¬ e ≤ N), (1 - qVar ^ e)) =
        PowerSeries.coeff d 1 := by
    refine coeff_prod_one_sub_qVar_pow_of_gt _ _ fun e he => ?_
    simp only [Finset.mem_filter, not_le] at he
    exact he.2
  rw [coeff_mul_eq_of_coeff_le hbig _ n hn, mul_one]
  congr 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range, S0, S1, S2]
  constructor
  · rintro ⟨(⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩, hle⟩
    · refine ⟨⟨by nlinarith, hle⟩, Or.inl (Nat.mul_mod_right M (t + 1))⟩
    · refine ⟨⟨by omega, hle⟩, Or.inr (Or.inl ?_)⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · have hMge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      refine ⟨⟨by omega, hle⟩, Or.inr (Or.inr ?_)⟩
      have : M * (t + 1) - s = M * t + (M - s) := by rw [Nat.mul_add, mul_one]; omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · rintro ⟨⟨h1, hN⟩, h0 | hs | hms⟩
    · have hdiv := Nat.div_add_mod e M
      have hM3 : 3 ≤ M := by omega
      have hq3 : 3 * (e / M) ≤ M * (e / M) := Nat.mul_le_mul_right (e / M) hM3
      have hpos : 1 ≤ e / M := by
        by_contra h
        have h0' : e / M = 0 := by omega
        rw [h0', mul_zero, h0] at hdiv
        omega
      refine ⟨Or.inl (Or.inl ⟨e / M - 1, by omega, ?_⟩), hN⟩
      rw [Nat.sub_add_cancel hpos]
      omega
    · have hdiv := Nat.div_add_mod e M
      have hM3 : 3 ≤ M := by omega
      have hq3 : 3 * (e / M) ≤ M * (e / M) := Nat.mul_le_mul_right (e / M) hM3
      refine ⟨Or.inl (Or.inr ⟨e / M, by omega, by omega⟩), hN⟩
    · have hdiv := Nat.div_add_mod e M
      have hM3 : 3 ≤ M := by omega
      have hq3 : 3 * (e / M) ≤ M * (e / M) := Nat.mul_le_mul_right (e / M) hM3
      refine ⟨Or.inr ⟨e / M, by omega, ?_⟩, hN⟩
      rw [Nat.mul_add, mul_one]
      omega

private lemma case_a_eq_two {m r : ℕ} (hr : r ≤ m) :
    ∃ j : ℕ → ℕ,
      (∀ v < 2, 0 < j v) ∧
      (∑ v ∈ Finset.range 2, j v) = 2 + (2 * m + 1) ∧
      (∀ i, 0 ≤ characterExponent 2 (2 * m + 1) j i) ∧
      ∀ k, sumCoeff 2 (2 * m + 1) r k = productCoeff 2 (2 * m + 1) j k := by
  set M := 2 * (m + 1) + 1
  set s := m + 1 - r
  have hs1 : 1 ≤ s := by omega
  have hsm : s ≤ m + 1 := by omega
  have h2s : 2 * s < M := by omega
  let j : ℕ → ℕ := fun v => if v % 2 = 0 then s else M - s
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simp only [j]
    split_ifs <;> omega
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [j, Nat.zero_mod, ↓reduceIte, Nat.one_mod, one_ne_zero]
    omega
  · intro i
    rw [characterExponent_two hs1 hsm i]
    split_ifs <;> norm_num
  · intro N
    rw [sumCoeff_two_eq_eval1_andrewsS hr N]
    have hpoch := coeff_pochhammer_mul_eval1_andrewsS hs1 hsm N
    have hjtp := jtp_prod_coeff_eq_filtered_poch (M := M) hs1 h2s N
    have hkey : ∀ n ≤ N,
        PowerSeries.coeff n (pochhammer N * eval1 (andrewsS m s)) =
          PowerSeries.coeff n
            (∏ e ∈ (Finset.Icc 1 N).filter (fun e => e % M = 0 ∨ e % M = s ∨ e % M = M - s),
              (1 - qVar ^ e)) := by
      intro n hn
      rw [hpoch n hn, hjtp n hn]
    -- Multiply both sides by invPochhammer N
    have hmul := coeff_mul_eq_of_coeff_le hkey (invPochhammer N) N le_rfl
    have hLHS : invPochhammer N * (pochhammer N * eval1 (andrewsS m s)) =
        eval1 (andrewsS m s) := by
      rw [← mul_assoc, invPochhammer_mul_pochhammer, one_mul]
    rw [hLHS] at hmul
    rw [hmul]
    -- Simplify RHS to productCoeff 2 (2 * m + 1) j N
    unfold productCoeff
    congr 1
    let P : ℕ → Prop := fun e => e % M = 0 ∨ e % M = s ∨ e % M = M - s
    have hinv_Icc : invPochhammer N = ∏ e ∈ Finset.Icc 1 N, geometric e := by
      unfold invPochhammer
      refine Finset.prod_nbij' (fun i => i + 1) (fun e => e - 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro e he; rw [Finset.mem_Icc] at he; rw [Finset.mem_range]; omega
      · intro i _; omega
      · intro e he; rw [Finset.mem_Icc] at he; omega
      · intro i _; rfl
    rw [hinv_Icc, ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 N) P]
    have hcancel :
        (∏ e ∈ (Finset.Icc 1 N).filter P, geometric e) *
          (∏ e ∈ (Finset.Icc 1 N).filter P, (1 - qVar ^ e)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun e he => ?_
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      exact geometric_mul_one_sub_qVar_pow (by omega)
    have hrearr :
        (∏ e ∈ (Finset.Icc 1 N).filter P, geometric e) *
            (∏ e ∈ (Finset.Icc 1 N).filter (fun e => ¬ P e), geometric e) *
          (∏ e ∈ (Finset.Icc 1 N).filter P, (1 - qVar ^ e)) =
        ∏ e ∈ (Finset.Icc 1 N).filter (fun e => ¬ P e), geometric e := by
      calc
        (∏ e ∈ (Finset.Icc 1 N).filter P, geometric e) *
            (∏ e ∈ (Finset.Icc 1 N).filter (fun e => ¬ P e), geometric e) *
          (∏ e ∈ (Finset.Icc 1 N).filter P, (1 - qVar ^ e))
            = ((∏ e ∈ (Finset.Icc 1 N).filter P, geometric e) *
                (∏ e ∈ (Finset.Icc 1 N).filter P, (1 - qVar ^ e))) *
              (∏ e ∈ (Finset.Icc 1 N).filter (fun e => ¬ P e), geometric e) := by ring
        _ = ∏ e ∈ (Finset.Icc 1 N).filter (fun e => ¬ P e), geometric e := by
              rw [hcancel, one_mul]
    change ((∏ e ∈ (Finset.Icc 1 N).filter P, geometric e) *
        (∏ e ∈ (Finset.Icc 1 N).filter (fun e => ¬ P e), geometric e)) *
      (∏ e ∈ (Finset.Icc 1 N).filter P, (1 - qVar ^ e)) = _
    rw [hrearr]
    have hprod_rhs :
        (∏ i ∈ Finset.range N, geometric (i + 1) ^ (characterExponent 2 (2 * m + 1) j (i + 1)).toNat) =
          ∏ e ∈ Finset.Icc 1 N, if ¬ P e then geometric e else 1 := by
      refine Finset.prod_nbij' (fun i => i + 1) (fun e => e - 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro e he; rw [Finset.mem_Icc] at he; rw [Finset.mem_range]; omega
      · intro i _; omega
      · intro e he; rw [Finset.mem_Icc] at he; omega
      · intro i _
        rw [characterExponent_two hs1 hsm (i + 1)]
        by_cases hP : P (i + 1)
        · rw [if_pos hP, if_neg (not_not.mpr hP)]; simp
        · rw [if_neg hP, if_pos hP]; simp
    rw [hprod_rhs, Finset.prod_ite, Finset.prod_const_one, mul_one]

end

end OMA.Proof_arxiv_2608_16086_R1_H1

theorem OMA.solution : OMA.R_arxiv_2608_16086_R1.H1 := by
  intro a b ha ha2 hab hcop r hr
  have ha12 : a = 1 ∨ a = 2 := by omega
  rcases ha12 with rfl | rfl
  · exact OMA.Proof_arxiv_2608_16086_R1_H1.case_a_eq_one hr
  · have hb_odd : b % 2 = 1 := by
      have hnot2 : ¬ 2 ∣ b := by
        intro h2
        have hgcd := Nat.dvd_gcd (dvd_refl 2) h2
        rw [hcop.gcd_eq_one] at hgcd
        omega
      omega
    set m := b / 2
    have hbm : b = 2 * m + 1 := by omega
    have hrm : r ≤ m := by omega
    rw [hbm]
    exact OMA.Proof_arxiv_2608_16086_R1_H1.case_a_eq_two hrm
