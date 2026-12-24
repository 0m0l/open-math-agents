import OMAReductions.R_PartitionParity_subbarao_even_R1_H1_R1
import Mathlib

/-!
Primes splitting a monic separable integer polynomial have divergent reciprocal sum.

Route: let `L` be the splitting field of `f` over `ℚ`. A prime ideal `P` of `𝓞 L` of prime norm `p`
has residue field `ZMod p`, so `f` splits mod `p`; away from the norm of the product of root
differences the roots stay distinct, hence `f mod p ∣ X^p - X`. Divergence of the sum of `1/N P` over
such `P` comes from a truncated Euler product bounded below by the sum of `1/N I` over ideals,
which is unbounded by Mathlib's ideal-counting asymptotic `Ideal.tendsto_norm_le_div_atTop` (dyadic
blocks); prime ideals of non-prime norm and excluded primes contribute a bounded amount, and at most
`[L:ℚ]` prime ideals lie over each rational prime.
-/

open Polynomial NumberField UniqueFactorizationMonoid

namespace Q20SplitPrimes

variable {K : Type*} [Field K] [NumberField K]

/-- Ideals of norm at most `x` (including `⊥`). -/
noncomputable def U (K : Type*) [Field K] [NumberField K] (x : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) x).toFinset

lemma mem_U {x : ℕ} {I : Ideal (𝓞 K)} : I ∈ U K x ↔ Ideal.absNorm I ≤ x := by
  simp [U]

/-- Nonzero maximal ideals of norm at most `x`. -/
noncomputable def S (K : Type*) [Field K] [NumberField K] (x : ℕ) : Finset (Ideal (𝓞 K)) := by
  classical exact (U K x).filter (fun P => P.IsMaximal ∧ P ≠ ⊥)

lemma mem_S {x : ℕ} {P : Ideal (𝓞 K)} : P ∈ S K x ↔ Ideal.absNorm P ≤ x ∧ P.IsMaximal ∧ P ≠ ⊥ := by
  classical
  simp [S, mem_U]

lemma absNorm_eq_prod (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Ideal.absNorm I = ((normalizedFactors I).map Ideal.absNorm).prod := by
  have h := prod_normalizedFactors (show I ≠ 0 from hI)
  rw [associated_iff_eq] at h
  conv_lhs => rw [← h]
  exact map_multiset_prod Ideal.absNorm _

lemma factor_mem_S {x : ℕ} {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hIx : Ideal.absNorm I ≤ x)
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ normalizedFactors I) : Q ∈ S K x := by
  have hpr := prime_of_normalized_factor Q hQ
  have hQ0 : Q ≠ ⊥ := hpr.ne_zero
  have hQp : Q.IsPrime := Ideal.isPrime_of_prime hpr
  have hdvd : Q ∣ I := dvd_of_mem_normalizedFactors hQ
  have h1 : Ideal.absNorm Q ∣ Ideal.absNorm I :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  have hI0 : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  refine mem_S.2 ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hI0) h1).trans hIx,
    hQp.isMaximal hQ0, hQ0⟩

lemma two_le_absNorm {P : Ideal (𝓞 K)} (hP : P.IsMaximal) (hP0 : P ≠ ⊥) : 2 ≤ Ideal.absNorm P := by
  have h0 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h1 : Ideal.absNorm P ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
  omega

/-- Truncated Euler product inequality. -/
lemma euler_le (x : ℕ) :
    ∑ I ∈ U K x, (1 / (Ideal.absNorm I : ℝ)) ≤
      ∏ P ∈ S K x, ∑ k ∈ Finset.range (x + 1), (1 / (Ideal.absNorm P : ℝ)) ^ k := by
  classical
  set T := (U K x).filter (fun I => I ≠ ⊥) with hT
  have hsplit : ∑ I ∈ U K x, (1 / (Ideal.absNorm I : ℝ)) = ∑ I ∈ T, (1 / (Ideal.absNorm I : ℝ)) := by
    rw [hT, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I _
    split_ifs with h
    · rfl
    · push Not at h; subst h; simp
  rw [hsplit, ← Finset.prod_coe_sort, Finset.prod_univ_sum]
  let φ : Ideal (𝓞 K) → (S K x → ℕ) := fun I P => (normalizedFactors I).count P.1
  let g : (S K x → ℕ) → ℝ := fun e => ∏ P : S K x, (1 / (Ideal.absNorm P.1 : ℝ)) ^ (e P)
  have hval : ∀ I ∈ T, g (φ I) = 1 / (Ideal.absNorm I : ℝ) := by
    intro I hI
    obtain ⟨hIU, hI0⟩ := Finset.mem_filter.1 hI
    have hsub : (normalizedFactors I).toFinset ⊆ S K x := fun Q hQ =>
      factor_mem_S hI0 (mem_U.1 hIU) (Multiset.mem_toFinset.1 hQ)
    have hNn : Ideal.absNorm I = ∏ P ∈ S K x, Ideal.absNorm P ^ (normalizedFactors I).count P := by
      rw [absNorm_eq_prod I hI0, Finset.prod_multiset_map_count]
      apply Finset.prod_subset hsub
      intro P _ hP
      rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hP
      rw [hP, pow_zero]
    have hN : (Ideal.absNorm I : ℝ) = ∏ P ∈ S K x, (Ideal.absNorm P : ℝ) ^ (normalizedFactors I).count P := by
      rw [hNn]; push_cast; rfl
    rw [hN, ← Finset.prod_coe_sort (S K x)]
    simp only [g, φ, one_div, inv_pow]
    rw [Finset.prod_inv_distrib]
  have hinj : Set.InjOn φ T := by
    intro I hI J hJ hIJ
    obtain ⟨hIU, hI0⟩ := Finset.mem_filter.1 hI
    obtain ⟨hJU, hJ0⟩ := Finset.mem_filter.1 hJ
    have hnf : normalizedFactors I = normalizedFactors J := by
      ext Q
      by_cases hQ : Q ∈ S K x
      · exact congrFun hIJ ⟨Q, hQ⟩
      · have h1 : Q ∉ normalizedFactors I := fun h => hQ (factor_mem_S hI0 (mem_U.1 hIU) h)
        have h2 : Q ∉ normalizedFactors J := fun h => hQ (factor_mem_S hJ0 (mem_U.1 hJU) h)
        rw [Multiset.count_eq_zero.2 h1, Multiset.count_eq_zero.2 h2]
    have hI := prod_normalizedFactors (show I ≠ 0 from hI0)
    have hJ := prod_normalizedFactors (show J ≠ 0 from hJ0)
    rw [associated_iff_eq] at hI hJ
    rw [← hI, ← hJ, hnf]
  have hmaps : ∀ I ∈ T, φ I ∈ Fintype.piFinset (fun _ : S K x => Finset.range (x + 1)) := by
    intro I hI
    obtain ⟨hIU, hI0⟩ := Finset.mem_filter.1 hI
    rw [Fintype.mem_piFinset]
    intro P
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hc : (normalizedFactors I).count P.1 ≤ Multiset.card (normalizedFactors I) :=
      Multiset.count_le_card _ _
    have h2 : 2 ^ Multiset.card (normalizedFactors I) ≤ Ideal.absNorm I := by
      rw [absNorm_eq_prod I hI0]
      have := Multiset.pow_card_le_prod (s := (normalizedFactors I).map Ideal.absNorm) (a := 2) (by
        intro n hn
        obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hn
        have hQS := mem_S.1 (factor_mem_S hI0 (mem_U.1 hIU) hQ)
        exact two_le_absNorm hQS.2.1 hQS.2.2)
      simpa using this
    have h3 : Multiset.card (normalizedFactors I) < 2 ^ Multiset.card (normalizedFactors I) :=
      Nat.lt_two_pow_self
    have := mem_U.1 hIU
    show (normalizedFactors I).count P.1 ≤ x
    omega
  calc ∑ I ∈ T, 1 / (Ideal.absNorm I : ℝ) = ∑ I ∈ T, g (φ I) :=
        Finset.sum_congr rfl fun I hI => (hval I hI).symm
    _ = ∑ e ∈ T.image φ, g e := (Finset.sum_image hinj).symm
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : S K x => Finset.range (x + 1)), g e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 he
          exact hmaps I hI
        · intro e _ _
          exact Finset.prod_nonneg fun P _ => by positivity
    _ = _ := rfl


lemma geo_le_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (m : ℕ) :
    ∑ k ∈ Finset.range m, t ^ k ≤ Real.exp (2 * t) := by
  have ht1 : t < 1 := by linarith
  have hg : ∑ k ∈ Finset.range m, t ^ k ≤ t ^ 0 / (1 - t) := by
    rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one h0 ht1
  have h2 : t ^ 0 / (1 - t) ≤ 1 + 2 * t := by
    rw [pow_zero, div_le_iff₀ (by linarith)]; nlinarith
  have h3 := Real.add_one_le_exp (2 * t)
  linarith

lemma inv_norm_bounds {P : Ideal (𝓞 K)} (hP : P.IsMaximal) :
    0 ≤ 1 / (Ideal.absNorm P : ℝ) ∧ 1 / (Ideal.absNorm P : ℝ) ≤ 1 / 2 := by
  refine ⟨by positivity, ?_⟩
  by_cases h0 : Ideal.absNorm P = 0
  · rw [h0]; norm_num
  · have h1 : Ideal.absNorm P ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
    have h2 : (2 : ℝ) ≤ Ideal.absNorm P := by exact_mod_cast (show 2 ≤ Ideal.absNorm P by omega)
    exact one_div_le_one_div_of_le (by norm_num) h2

lemma Z_le_exp (x : ℕ) :
    ∑ I ∈ U K x, (1 / (Ideal.absNorm I : ℝ)) ≤
      Real.exp (2 * ∑ P ∈ S K x, (1 / (Ideal.absNorm P : ℝ))) := by
  refine (euler_le x).trans ?_
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro P _; exact Finset.sum_nonneg fun k _ => by positivity
  · intro P hP
    obtain ⟨h0, h1⟩ := inv_norm_bounds (mem_S.1 hP).2.1
    exact geo_le_exp h0 h1 _

lemma card_U_eq (N : ℕ) :
    (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ ((N : ℕ) : ℝ)} : ℝ) = ((U K N).card : ℝ) := by
  have e : {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ ((N : ℕ) : ℝ)} ≃
      ↥{I : Ideal (𝓞 K) | Ideal.absNorm I ≤ N} :=
    Equiv.subtypeEquivRight (fun I => by simp)
  rw [Nat.card_congr e, Nat.card_eq_card_finite_toFinset (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N)]
  rfl

lemma Z_step (m : ℕ) :
    ∑ I ∈ U K (2 ^ m), (1 / (Ideal.absNorm I : ℝ)) +
      (((U K (2 ^ (m + 1))).card : ℝ) - ((U K (2 ^ m)).card : ℝ)) / 2 ^ (m + 1) ≤
    ∑ I ∈ U K (2 ^ (m + 1)), (1 / (Ideal.absNorm I : ℝ)) := by
  have hsub : U K (2 ^ m) ⊆ U K (2 ^ (m + 1)) := by
    intro I hI; rw [mem_U] at hI ⊢; exact hI.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [← Finset.sum_sdiff hsub, add_comm]
  apply add_le_add_left
  have hcard : ((U K (2 ^ (m + 1))).card : ℝ) - ((U K (2 ^ m)).card : ℝ) =
      ((U K (2 ^ (m + 1)) \ U K (2 ^ m)).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hcard, div_eq_mul_one_div, ← nsmul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro I hI
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hI
  rw [mem_U] at h1 h2
  have hpos : (0 : ℝ) < Ideal.absNorm I := by
    have : 0 < Ideal.absNorm I := by have := Nat.one_le_two_pow (n := m); omega
    exact_mod_cast this
  apply one_div_le_one_div_of_le hpos
  exact_mod_cast h1

lemma Z_unbounded (B : ℝ) : ∃ x : ℕ, B ≤ ∑ I ∈ U K x, (1 / (Ideal.absNorm I : ℝ)) := by
  set ρ := dedekindZeta_residue K with hρ
  have hρpos : 0 < ρ := dedekindZeta_residue_pos K
  have ht := (Ideal.tendsto_norm_le_div_atTop K).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have ht' : Filter.Tendsto (fun m : ℕ => ((U K (2 ^ m)).card : ℝ) / 2 ^ m) Filter.atTop (nhds ρ) := by
    refine ht.congr fun m => ?_
    simp only [Function.comp_apply]
    have := card_U_eq (K := K) (2 ^ m)
    push_cast at this
    rw [this]
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 ht') (ρ / 6) (by positivity))
  have hinc : ∀ m ≥ m0, ∑ I ∈ U K (2 ^ m), (1 / (Ideal.absNorm I : ℝ)) + ρ / 4 ≤
      ∑ I ∈ U K (2 ^ (m + 1)), (1 / (Ideal.absNorm I : ℝ)) := by
    intro m hm
    have h1 := hm0 m hm
    have h2 := hm0 (m + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at h1 h2
    have key : (((U K (2 ^ (m + 1))).card : ℝ) - ((U K (2 ^ m)).card : ℝ)) / 2 ^ (m + 1) =
        ((U K (2 ^ (m + 1))).card : ℝ) / 2 ^ (m + 1) - (((U K (2 ^ m)).card : ℝ) / 2 ^ m) / 2 := by
      field_simp; ring
    have := Z_step (K := K) m
    rw [key] at this
    linarith
  have hZnn : ∀ n : ℕ, 0 ≤ ∑ I ∈ U K n, (1 / (Ideal.absNorm I : ℝ)) :=
    fun n => Finset.sum_nonneg fun I _ => by positivity
  have hgrow : ∀ j : ℕ, (j : ℝ) * (ρ / 4) ≤ ∑ I ∈ U K (2 ^ (m0 + j)), (1 / (Ideal.absNorm I : ℝ)) := by
    intro j
    induction j with
    | zero => simpa using hZnn _
    | succ j ih =>
      have := hinc (m0 + j) (by omega)
      rw [show m0 + (j + 1) = m0 + j + 1 by ring]
      push_cast
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (B / (ρ / 4))
  refine ⟨2 ^ (m0 + j), le_trans ?_ (hgrow j)⟩
  rw [div_lt_iff₀ (by positivity)] at hj
  linarith

lemma absNorm_span_natCast (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have : ((p : 𝓞 K)) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp [Int.natAbs_pow]

lemma absNorm_dvd_of_mem (p : ℕ) (P : Ideal (𝓞 K)) (h : (p : 𝓞 K) ∈ P) :
    Ideal.absNorm P ∣ p ^ Module.finrank ℚ K := by
  rw [← absNorm_span_natCast]
  apply Ideal.absNorm_dvd_absNorm_of_le
  rw [Ideal.span_le]; simpa using h

lemma card_le_of_mem (p : ℕ) (hp : p.Prime) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, P.IsMaximal ∧ (p : 𝓞 K) ∈ P) : T.card ≤ Module.finrank ℚ K := by
  classical
  have hdvd : (∏ P ∈ T, P) ∣ Ideal.span {(p : 𝓞 K)} := by
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hne
      exact (Ideal.isCoprime_iff_sup_eq).2 (Ideal.IsMaximal.coprime_of_ne (hT P hP).1 (hT Q hQ).1 hne)
    · intro P hP
      rw [Ideal.dvd_iff_le, Ideal.span_le]; simpa using (hT P hP).2
  have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [absNorm_span_natCast, map_prod] at h1
  have h2 : p ^ T.card ∣ ∏ P ∈ T, Ideal.absNorm P := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro P hP
    obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hp).1 (absNorm_dvd_of_mem p P (hT P hP).2)
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero, Ideal.absNorm_eq_one_iff] at hkeq
      exact (hT P hP).1.ne_top hkeq
    rw [hkeq]; exact dvd_pow_self p hk0
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (h2.trans h1)

/-- The residue characteristic of a nonzero prime. -/
lemma prime_norm (P : Ideal (𝓞 K)) [hPm : P.IsMaximal] (hP : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P = p ^ k := by
  haveI : NeZero P := ⟨hP⟩
  refine ⟨_, Nat.absNorm_under_prime P, Int.absNorm_under_mem P, ?_⟩
  obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow (Nat.absNorm_under_prime P)).1
    (absNorm_dvd_of_mem _ P (Int.absNorm_under_mem P))
  refine ⟨k, Nat.one_le_iff_ne_zero.2 ?_, hkeq⟩
  rintro rfl
  rw [pow_zero, Ideal.absNorm_eq_one_iff] at hkeq
  exact hPm.ne_top hkeq


lemma bad_le (E : Finset ℕ) (P : Ideal (𝓞 K)) (hP : P.IsMaximal) (hP0 : P ≠ ⊥)
    (hbad : ¬ ((Ideal.absNorm P).Prime ∧ Ideal.absNorm P ∉ E)) :
    1 / (Ideal.absNorm P : ℝ) ≤
      1 / ((Ideal.absNorm (Ideal.under ℤ P) : ℕ) : ℝ) ^ 2 +
        (if Ideal.absNorm (Ideal.under ℤ P) ∈ E then 1 else 0) := by
  haveI : NeZero P := ⟨hP0⟩
  set p := Ideal.absNorm (Ideal.under ℤ P) with hp
  have hpp : p.Prime := Nat.absNorm_under_prime P
  obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hpp).1
    (absNorm_dvd_of_mem _ P (Int.absNorm_under_mem P))
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hkeq
    exact hP.ne_top hkeq
  have hnn : (0 : ℝ) ≤ (if p ∈ E then 1 else 0) := by split_ifs <;> norm_num
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  by_cases hk1 : k = 1
  · subst hk1
    rw [pow_one] at hkeq
    have hE : p ∈ E := by
      by_contra hE; apply hbad; rw [hkeq]; exact ⟨hpp, hE⟩
    rw [if_pos hE, hkeq]
    have : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hle : (p : ℝ) ^ 2 ≤ (Ideal.absNorm P : ℝ) := by
      rw [hkeq]; push_cast
      exact pow_le_pow_right₀ (by linarith) hk2
    have : 1 / (Ideal.absNorm P : ℝ) ≤ 1 / (p : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith

lemma sum_inv_sq_le (t : Finset ℕ) : ∑ p ∈ t, 1 / ((p : ℕ) : ℝ) ^ 2 ≤ 3 := by
  have h := sum_le_hasSum t (fun i _ => by positivity) hasSum_zeta_two
  have hpi : Real.pi ^ 2 / 6 ≤ 3 := by
    have := Real.pi_lt_four
    have := Real.pi_pos
    nlinarith
  linarith

lemma analytic (E : Finset ℕ) (B : ℝ) : ∃ x : ℕ,
    B ≤ ∑ P ∈ (S K x).filter (fun P => (Ideal.absNorm P).Prime ∧ Ideal.absNorm P ∉ E),
      (1 / (Ideal.absNorm P : ℝ)) := by
  classical
  set n := Module.finrank ℚ K with hn
  set B' := B + n * (3 + E.card) with hB'
  obtain ⟨x, hx⟩ := Z_unbounded (K := K) (Real.exp (2 * B'))
  refine ⟨x, ?_⟩
  have hS : B' ≤ ∑ P ∈ S K x, (1 / (Ideal.absNorm P : ℝ)) := by
    have := hx.trans (Z_le_exp x)
    rw [Real.exp_le_exp] at this
    linarith
  set rc : Ideal (𝓞 K) → ℕ := fun P => Ideal.absNorm (Ideal.under ℤ P) with hrc
  set h : ℕ → ℝ := fun p => 1 / (p : ℝ) ^ 2 + (if p ∈ E then 1 else 0) with hh
  have hbad : ∑ P ∈ (S K x).filter (fun P => ¬ ((Ideal.absNorm P).Prime ∧ Ideal.absNorm P ∉ E)),
      (1 / (Ideal.absNorm P : ℝ)) ≤ n * (3 + E.card) := by
    calc _ ≤ ∑ P ∈ (S K x).filter (fun P => ¬ ((Ideal.absNorm P).Prime ∧ Ideal.absNorm P ∉ E)),
          h (rc P) := by
          apply Finset.sum_le_sum
          intro P hP
          obtain ⟨hPS, hPb⟩ := Finset.mem_filter.1 hP
          obtain ⟨_, hPm, hP0⟩ := mem_S.1 hPS
          exact bad_le E P hPm hP0 hPb
      _ ≤ ∑ P ∈ S K x, h (rc P) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro P _ _
          simp only [hh]; split_ifs <;> positivity
      _ = ∑ p ∈ (S K x).image rc, ∑ P ∈ (S K x).filter (fun P => rc P = p), h (rc P) :=
          (Finset.sum_fiberwise_of_maps_to (fun P hP => Finset.mem_image_of_mem rc hP) _).symm
      _ = ∑ p ∈ (S K x).image rc, ((S K x).filter (fun P => rc P = p)).card * h p := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_congr rfl (g := fun _ => h p), Finset.sum_const, nsmul_eq_mul]
          intro P hP
          rw [(Finset.mem_filter.1 hP).2]
      _ ≤ ∑ p ∈ (S K x).image rc, (n : ℝ) * h p := by
          apply Finset.sum_le_sum
          intro p hp
          have hhp : 0 ≤ h p := by simp only [hh]; split_ifs <;> positivity
          apply mul_le_mul_of_nonneg_right _ hhp
          obtain ⟨P0, hP0S, rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨_, _, hP00⟩ := mem_S.1 hP0S
          haveI : NeZero P0 := ⟨hP00⟩
          exact_mod_cast card_le_of_mem (rc P0) (Nat.absNorm_under_prime P0) _ (fun P hP => by
            obtain ⟨hPS, hPe⟩ := Finset.mem_filter.1 hP
            obtain ⟨_, hPm, _⟩ := mem_S.1 hPS
            refine ⟨hPm, ?_⟩
            rw [← hPe]
            exact Int.absNorm_under_mem P)
      _ = n * (∑ p ∈ (S K x).image rc, 1 / (p : ℝ) ^ 2 +
            ∑ p ∈ (S K x).image rc, (if p ∈ E then (1 : ℝ) else 0)) := by
          rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ n * (3 + E.card) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply add_le_add (sum_inv_sq_le _)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.1 hp).2)
  have hsplit := Finset.sum_filter_add_sum_filter_not (S K x)
    (fun P => (Ideal.absNorm P).Prime ∧ Ideal.absNorm P ∉ E) (fun P => 1 / (Ideal.absNorm P : ℝ))
  linarith

lemma alg (f : ℤ[X]) (hf : f.Monic) (hs : (f.map (algebraMap ℤ K)).Splits)
    (hsep : (f.map (algebraMap ℤ K)).roots.Nodup) :
    ∃ N : ℕ, 0 < N ∧ ∀ (P : Ideal (𝓞 K)) (_ : P.IsMaximal) (p : ℕ), p.Prime →
      Ideal.absNorm P = p → ¬ p ∣ N →
      f.map (Int.castRingHom (ZMod p)) ∣ X ^ p - X := by
  classical
  set F : (𝓞 K)[X] := f.map (algebraMap ℤ (𝓞 K)) with hF
  have hFK : F.map (algebraMap (𝓞 K) K) = f.map (algebraMap ℤ K) := by
    rw [hF, Polynomial.map_map]; congr 1
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  have hFs : F.Splits := by
    refine Splits.of_splits_map_of_injective hinj (by rwa [hFK]) ?_
    intro a ha
    rw [hFK, mem_roots (hf.map _).ne_zero, IsRoot, eval_map] at ha
    have hint : IsIntegral ℤ a := ⟨f, hf, ha⟩
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 hint
    exact ⟨y, hy⟩
  have hFm : F.Monic := hf.map _
  have hFnd : F.roots.Nodup := by
    have h := hFs.roots_map_of_injective hinj
    rw [hFK] at h
    rw [h] at hsep
    exact Multiset.Nodup.of_map _ hsep
  set R := F.roots.toFinset with hR
  set δ : 𝓞 K := ∏ x ∈ R.offDiag, (x.1 - x.2) with hδ
  have hδ0 : δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
    sub_ne_zero.2 (Finset.mem_offDiag.1 hx).2.2
  refine ⟨Ideal.absNorm (Ideal.span {δ}), Nat.pos_of_ne_zero ?_, ?_⟩
  · rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hδ0
  intro P hPm p hp hNP hpN
  have hδP : δ ∉ P := by
    intro h
    apply hpN
    rw [← hNP]
    apply Ideal.absNorm_dvd_absNorm_of_le
    rw [Ideal.span_le]; simpa using h
  have hinjP : ∀ x ∈ F.roots, ∀ y ∈ F.roots,
      Ideal.Quotient.mk P x = Ideal.Quotient.mk P y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    apply hδP
    have hmem : (x - y) ∈ P := Ideal.Quotient.eq.1 hxy
    have hdvd : (x - y) ∣ δ := by
      have : (x, y) ∈ R.offDiag := Finset.mem_offDiag.2
        ⟨Multiset.mem_toFinset.2 hx, Multiset.mem_toFinset.2 hy, hne⟩
      exact Finset.dvd_prod_of_mem (fun z : 𝓞 K × 𝓞 K => z.1 - z.2) this
    exact Ideal.mem_of_dvd _ hdvd hmem
  have hP0 : P ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hNP; exact hp.ne_zero hNP.symm
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  haveI : Finite (𝓞 K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 K ⧸ P) = p := by
    rw [← hNP, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let e : ZMod p ≃+* (𝓞 K ⧸ P) := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp hcard
  haveI : Fact p.Prime := ⟨hp⟩
  set β : Multiset (ZMod p) := F.roots.map (fun a => e.symm (Ideal.Quotient.mk P a)) with hβ
  have hfeq : f.map (Int.castRingHom (ZMod p)) = (β.map (fun b => X - C b)).prod := by
    have h1 : f.map (Int.castRingHom (ZMod p)) =
        (F.map (Ideal.Quotient.mk P)).map (e.symm : (𝓞 K ⧸ P) →+* ZMod p) := by
      rw [hF, Polynomial.map_map, Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
    rw [h1, hFs.eq_prod_roots_of_monic hFm, Polynomial.map_multiset_prod,
      Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map, hβ, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have hβnd : β.Nodup := by
    rw [hβ]
    refine Multiset.Nodup.map_on ?_ hFnd
    intro x hx y hy hxy
    exact hinjP x hx y hy (e.symm.injective hxy)
  rw [hfeq]
  have hle : β ≤ (X ^ p - X : (ZMod p)[X]).roots := by
    have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [ZMod.card] at hroots
    rw [hroots, Multiset.le_iff_subset hβnd]
    intro x _; exact Finset.mem_univ_val x
  exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans
    (prod_multiset_X_sub_C_dvd _)


theorem split_primes_recip_unbounded (f : Polynomial ℤ) (M : ℕ) (B : ℝ)
    (hf : f.Monic ∧ 1 ≤ f.natDegree ∧ Squarefree (Polynomial.map (algebraMap ℤ ℚ) f))
    (hM : 1 ≤ M) :
    ∃ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ M ∧
        Polynomial.map (Int.castRingHom (ZMod p)) f ∣ Polynomial.X ^ p - Polynomial.X) ∧
      B ≤ ∑ p ∈ s, (1 / (p : ℝ)) := by
  classical
  obtain ⟨hfm, -, hsq⟩ := hf
  set g := f.map (algebraMap ℤ ℚ) with hg
  let L := g.SplittingField
  haveI : NumberField L :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective,
      to_finiteDimensional := inferInstance }
  have hmap : g.map (algebraMap ℚ L) = f.map (algebraMap ℤ L) := by
    rw [show g.map (algebraMap ℚ L) = (f.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L) from rfl,
      Polynomial.map_map]; congr 1
  have hs : (f.map (algebraMap ℤ L)).Splits := by
    rw [← hmap]; exact SplittingField.splits g
  have hsep : (f.map (algebraMap ℤ L)).roots.Nodup := by
    rw [← hmap]
    exact nodup_roots ((PerfectField.separable_iff_squarefree.2 hsq).map)
  obtain ⟨N, hN, halg⟩ := alg (K := L) f hfm hs hsep
  set n := Module.finrank ℚ L with hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Module.finrank_pos
  set E := (M * N).divisors with hE
  obtain ⟨x, hx⟩ := analytic (K := L) E (n * B)
  set G := (S L x).filter (fun P => (Ideal.absNorm P).Prime ∧ Ideal.absNorm P ∉ E) with hG
  refine ⟨G.image Ideal.absNorm, ?_, ?_⟩
  · intro p hp
    obtain ⟨P, hPG, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hPS, hPp, hPE⟩ := Finset.mem_filter.1 hPG
    obtain ⟨_, hPm, _⟩ := mem_S.1 hPS
    have hMN : M * N ≠ 0 := by positivity
    have hnd : ¬ Ideal.absNorm P ∣ M * N := fun h =>
      hPE (Nat.mem_divisors.2 ⟨h, hMN⟩)
    refine ⟨hPp, fun h => hnd (h.mul_right N), ?_⟩
    exact halg P hPm _ hPp rfl (fun h => hnd (h.mul_left M))
  · have hfib : ∑ P ∈ G, (1 / (Ideal.absNorm P : ℝ)) ≤ n * ∑ p ∈ G.image Ideal.absNorm, (1 / (p : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun P hP => Finset.mem_image_of_mem Ideal.absNorm hP),
        Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.sum_congr rfl (g := fun _ => 1 / (p : ℝ)), Finset.sum_const, nsmul_eq_mul]
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        obtain ⟨P0, hP0G, rfl⟩ := Finset.mem_image.1 hp
        have hpp := (Finset.mem_filter.1 hP0G).2.1
        exact_mod_cast card_le_of_mem _ hpp _ (fun P hP => by
          obtain ⟨hPG, hPe⟩ := Finset.mem_filter.1 hP
          obtain ⟨hPS, _, _⟩ := Finset.mem_filter.1 hPG
          obtain ⟨_, hPm, _⟩ := mem_S.1 hPS
          refine ⟨hPm, ?_⟩
          rw [← hPe]
          exact Ideal.absNorm_mem P)
      · intro P hP
        rw [(Finset.mem_filter.1 hP).2]
    have := hx.trans hfib
    exact le_of_mul_le_mul_left this hnpos

end Q20SplitPrimes


theorem OMA.solution : OMA.R_PartitionParity_subbarao_even_R1_H1_R1.H2 := by
  intro f M B hf hM
  exact Q20SplitPrimes.split_primes_recip_unbounded f M B hf hM
