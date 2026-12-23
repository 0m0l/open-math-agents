import OMAStatements.S_oeis_a023199
open ArithmeticFunction renaming sigma_apply → 𝓨,sigma → 𝓩,isMultiplicative_sigma → 𝓪
open Bool renaming or_eq_true → 𝓀,noConfusion → 𝓧
open Finset renaming mem_filter → 𝒞,mem_of_mem_erase → 𝒢,mem_erase → 𝒥,range → 𝒩,mem_range → 𝒬,mul_prod_erase → 𝒯,Ico → 𝒴,prod_le_prod → 𝒵,mem_insert → 𝓂,prod_nonneg → 𝓆,prod_congr → 𝓇,mem_union → 𝓉,prod_pos → 𝓊,mem_singleton → 𝓋,sum_le_sum_of_subset_of_nonneg → 𝓌,sum_congr → 𝓏,sum_pos → 𝓓,sum_sub_distrib → 𝓖,mem_union_right → 𝓗,single_le_sum → 𝓘,filter_insert → 𝓙,prod_insert → 𝓠,sum_pair → 𝓣,mem_Ico → 𝓦,sum_map → 𝓴,sum_le_sum → 𝓵,sum_eq_zero → 𝓶,sum_eq_single → 𝓷,subset_union_right → 𝓸,subset_union_left → 𝓹,prod_subset → 𝓺,prod_div_distrib → 𝓻,prod_Ico_succ_top → 𝓼,mul_sum → 𝓽
open Nat renaming Prime → 𝒦,factorization_mul → 𝒪,factorization_le_iff_dvd → 𝒱,mul_ne_zero → 𝒳,prime_of_mem_primeFactors → 𝒷,le_of_dvd → 𝒸,mul_pos → 𝒹,cast_nonneg → 𝒻,cast_pos → 𝒾,factorization_eq_zero_of_not_dvd → 𝒿,zero_le → 𝓁,succ_ne_zero → 𝓃,mem_primeFactors → 𝓅,sub_add_cancel → 𝓍,cast_sub → 𝓐,sub_pos_of_lt → 𝓑,prime_dvd_prime_iff_eq → 𝓔,succ_pos → 𝓚,cast_pow → 𝓛,factorization_pow → 𝓜,div_mul_le_self → 𝓢,div_add_mod → 𝓫,one_le_pow → 𝓭,sInf_mem → 𝓮,mul_comm → 𝓯,cast_mul → 𝓰,sInf_le → 𝓱,mod_lt → 𝓲
open Real renaming log → 𝒜,log_mul → 𝒰,log_pow → 𝒲,log_le_log → 𝒶,log_le_sub_one_of_pos → 𝒽,log_div → 𝓎,log_prod → 𝓬,log_two_lt_d9 → 𝓾,log_two_gt_d9 → 𝓿,log_inv → 𝔀
open Set renaming mem_Ici → 𝓈,mem_Ioi → 𝓒


open OMA.S_oeis_a023199

namespace OMA.P_oeis_a023199

/-! ## Part 1: Sum-of-divisors, abundancy ratio, and prime-power step ratios -/

private lemma sigma_eq_arith (k : ℕ) : sigma k = 𝓩                        1 k := by
  simp [sigma, 𝓨                             ]

private lemma sigma_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma (p ^ e) = ∑ i ∈ 𝒩            (e + 1), p ^ i := by
  rw [sigma, Nat.divisors_prime_pow hp, 𝓴             ]
  rfl

/-- Abundancy ratio `σ(k) / k` as a real number. -/
private noncomputable def abundancy (k : ℕ) : ℝ :=
  (sigma k : ℝ) / (k : ℝ)

/-- Abundancy ratio of a prime power `p^e`: `(p^(e+1) - 1) / (p^e * (p - 1))`. -/
private noncomputable def primeAbund (p e : ℕ) : ℝ :=
  ((p : ℝ) ^ (e + 1) - 1) / ((p : ℝ) ^ e * ((p : ℝ) - 1))

private lemma primeAbund_zero {p : ℕ} (hp : 2 ≤ p) : primeAbund p 0 = 1 := by
  unfold primeAbund
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  simp [hp1]

private lemma primeAbund_eq_geom {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    primeAbund p e = (∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i) / (p : ℝ) ^ e := by
  unfold primeAbund
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hpe : (p : ℝ) ^ e ≠ 0 := by
    have : (0 : ℝ) < p := by positivity
    positivity
  have hgeom : (∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i) * ((p : ℝ) - 1) =
      (p : ℝ) ^ (e + 1) - 1 := geom_sum_mul (p : ℝ) (e + 1)
  field_simp [hp1, hpe]
  linarith [hgeom]

private lemma primeAbund_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < primeAbund p e := by
  rw [primeAbund_eq_geom hp]
  have hp0 : (0 : ℝ) < p := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hsum : (0 : ℝ) < ∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i := by
    refine 𝓓              (fun i _ => pow_pos hp0 i) ⟨0, 𝒬.mpr                (𝓚            e)⟩
  exact div_pos hsum (pow_pos hp0 e)

private lemma abundancy_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) = primeAbund p e := by
  rw [abundancy, sigma_prime_pow hp, primeAbund_eq_geom hp.two_le]
  push_cast
  rfl

private lemma prod_prime_pow_factorization {k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS : k.primeFactors ⊆ S) :
    (∏ p ∈ S, p ^ k.factorization p) = k := by
  have hk0 : k ≠ 0 := hk.ne'
  have hsub : (∏ p ∈ k.primeFactors, p ^ k.factorization p) = ∏ p ∈ S, p ^ k.factorization p := by
    refine 𝓺                  hS fun p _ hp => ?_
    have h0 : k.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ k.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hmem
      exact hp hmem
    simp [h0]
  rw [← hsub]
  exact Nat.prod_factorization_pow_eq_self hk0

private lemma sigma_eq_prod_prime_pow {k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS : k.primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    sigma k = ∏ p ∈ S, sigma (p ^ k.factorization p) := by
  conv_lhs => rw [← prod_prime_pow_factorization hk S hS]
  rw [sigma_eq_arith]
  have hpair : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p => p ^ k.factorization p)) := by
    intro p hp q hq hpq
    exact ((hSp p hp).coprime_iff_not_dvd.mpr fun hdvd =>
      hpq (((𝓔                          (hSp p hp) (hSp q hq)).mp hdvd))).pow _ _
  rw [𝓪.map_prod                                         _ S hpair]
  refine 𝓇                 rfl fun p _ => ?_
  rw [sigma_eq_arith]

private lemma abundancy_eq_prod {k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS : k.primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    abundancy k = ∏ p ∈ S, primeAbund p (k.factorization p) := by
  unfold abundancy
  rw [sigma_eq_prod_prime_pow hk S hS hSp]
  conv_lhs =>
    arg 2
    rw [← prod_prime_pow_factorization hk S hS]
  push_cast
  rw [← 𝓻                      ]
  refine 𝓇                 rfl fun p hp => ?_
  have h := abundancy_prime_pow (hSp p hp) (k.factorization p)
  unfold abundancy at h
  push_cast at h
  exact h

/-- Ratio `primeAbund p (e + 1) / primeAbund p e`. -/
private noncomputable def stepRatio (p e : ℕ) : ℝ :=
  ((p : ℝ) ^ (e + 2) - 1) / ((p : ℝ) * ((p : ℝ) ^ (e + 1) - 1))

private lemma stepRatio_eq {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    primeAbund p (e + 1) / primeAbund p e = stepRatio p e := by
  unfold primeAbund stepRatio
  have hp0 : (0 : ℝ) < p := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hpe1 : (p : ℝ) ^ (e + 1) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) ^ (e + 1) := one_lt_pow₀ (by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith) (𝓃                e)
    linarith
  have hpe : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e hp0.ne'
  field_simp [hp0.ne', hp1, hpe1, hpe]
  ring

private lemma stepRatio_eq_one_add {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    stepRatio p e = 1 + ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (e + 1) - 1)) := by
  unfold stepRatio
  have hp0 : (0 : ℝ) < p := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hpe1 : (p : ℝ) ^ (e + 1) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) ^ (e + 1) := one_lt_pow₀ (by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith) (𝓃                e)
    linarith
  field_simp [hp0.ne', hpe1]
  ring

private lemma stepRatio_eq_one_add_geom {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    stepRatio p e = 1 + 1 / ((p : ℝ) * ∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i) := by
  rw [stepRatio_eq_one_add hp]
  have hp0 : (0 : ℝ) < p := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hgeom : (∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i) * ((p : ℝ) - 1) =
      (p : ℝ) ^ (e + 1) - 1 := geom_sum_mul (p : ℝ) (e + 1)
  have hsum : (0 : ℝ) < ∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i :=
    𝓓              (fun i _ => pow_pos hp0 i) ⟨0, 𝒬.mpr                (𝓚            e)⟩
  have hpe1 : (p : ℝ) ^ (e + 1) - 1 ≠ 0 := by
    rw [← hgeom]
    exact mul_ne_zero hsum.ne' hp1
  congr 1
  field_simp [hp0.ne', hpe1, hsum.ne']
  linarith [hgeom]

private lemma stepRatio_gt_one {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 1 < stepRatio p e := by
  rw [stepRatio_eq_one_add hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpe1 : (1 : ℝ) < (p : ℝ) ^ (e + 1) := one_lt_pow₀ (by linarith) (𝓃                e)
  have hpos : 0 < ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (e + 1) - 1)) := by
    apply div_pos <;> nlinarith
  linarith

private lemma stepRatio_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < stepRatio p e :=
  lt_trans zero_lt_one (stepRatio_gt_one hp e)

private lemma primeAbund_succ {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    primeAbund p (e + 1) = primeAbund p e * stepRatio p e := by
  rw [← stepRatio_eq hp]
  have hpos := (primeAbund_pos hp e).ne'
  field_simp [hpos]

private lemma primeAbund_mono {p : ℕ} (hp : 2 ≤ p) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    primeAbund p e₁ ≤ primeAbund p e₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    calc primeAbund p e₁ ≤ primeAbund p m := ih
      _ = primeAbund p m * 1 := (mul_one _).symm
      _ ≤ primeAbund p m * stepRatio p m := by
          exact mul_le_mul_of_nonneg_left (stepRatio_gt_one hp m).le (primeAbund_pos hp m).le
      _ = primeAbund p (m + 1) := (primeAbund_succ hp m).symm

private lemma stepRatio_anti_exp {p : ℕ} (hp : 2 ≤ p) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    stepRatio p e₂ ≤ stepRatio p e₁ := by
  rw [stepRatio_eq_one_add hp, stepRatio_eq_one_add hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : (p : ℝ) ^ (e₁ + 1) ≤ (p : ℝ) ^ (e₂ + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right h 1)
  have h1 : (1 : ℝ) < (p : ℝ) ^ (e₁ + 1) := one_lt_pow₀ (by linarith) (𝓃                e₁)
  have hd1 : 0 < (p : ℝ) * ((p : ℝ) ^ (e₁ + 1) - 1) := by nlinarith
  have hdle : (p : ℝ) * ((p : ℝ) ^ (e₁ + 1) - 1) ≤ (p : ℝ) * ((p : ℝ) ^ (e₂ + 1) - 1) := by
    nlinarith
  have := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ (p : ℝ) - 1) hd1 hdle
  linarith

private lemma stepRatio_anti_prime {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (e : ℕ) :
    stepRatio q e ≤ stepRatio p e := by
  have hq : 2 ≤ q := le_trans hp hpq
  rw [stepRatio_eq_one_add_geom hp, stepRatio_eq_one_add_geom hq]
  have hp0 : (0 : ℝ) < p := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hsum_pos : (0 : ℝ) < ∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i :=
    𝓓              (fun i _ => pow_pos hp0 i) ⟨0, 𝒬.mpr                (𝓚            e)⟩
  have hsum_le : ∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i ≤
      ∑ i ∈ 𝒩            (e + 1), (q : ℝ) ^ i :=
    𝓵                 fun i _ => pow_le_pow_left₀ hp0.le hpqR i
  have hden_pos : 0 < (p : ℝ) * ∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i :=
    mul_pos hp0 hsum_pos
  have hden_le : (p : ℝ) * ∑ i ∈ 𝒩            (e + 1), (p : ℝ) ^ i ≤
      (q : ℝ) * ∑ i ∈ 𝒩            (e + 1), (q : ℝ) ^ i :=
    mul_le_mul hpqR hsum_le hsum_pos.le (by linarith)
  have := one_div_le_one_div_of_le hden_pos hden_le
  linarith

private lemma primeAbund_div_eq_prod_stepRatio {p : ℕ} (hp : 2 ≤ p) {a b : ℕ} (hab : a ≤ b) :
    primeAbund p b / primeAbund p a = ∏ j ∈ 𝒴          a b, stepRatio p j := by
  induction hab with
  | refl =>
    simp [(primeAbund_pos hp a).ne']
  | @step m hm ih =>
    rw [𝓼                        hm, ← ih, primeAbund_succ hp m]
    ring

/-! ## Part 2: Monotonicity of prime exponents for `a n` -/

private lemma factorization_anti_of_minimal {n k : ℕ} (hk : 0 < k)
    (hσ : n * k ≤ sigma k)
    (hmin : ∀ m : ℕ, 0 < m → n * m ≤ sigma m → k ≤ m)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    k.factorization q ≤ k.factorization p := by
  by_contra hlt
  push Not at hlt
  set ep := k.factorization p
  set eq := k.factorization q
  set d := eq - ep
  have hd_pos : 0 < d := 𝓑                 hlt
  have hqdvd : q ^ d ∣ k := by
    rw [hq.pow_dvd_iff_le_factorization hk.ne']
    omega
  set k' := (k / q ^ d) * p ^ d
  have hk'_mul : k' * q ^ d = k * p ^ d := by
    calc k' * q ^ d = (k / q ^ d) * q ^ d * p ^ d := by ring
      _ = k * p ^ d := by rw [Nat.div_mul_cancel hqdvd]
  have hk'_pos : 0 < k' := by
    apply 𝒹          
    · exact Nat.div_pos (𝒸             hk hqdvd) (pow_pos hq.pos d)
    · exact pow_pos hp.pos d
  have hk'_lt : k' < k := by
    have hpow_lt : p ^ d < q ^ d := Nat.pow_lt_pow_left hpq hd_pos.ne'
    have h1 : k' * q ^ d < k * q ^ d := by
      rw [hk'_mul]
      exact Nat.mul_lt_mul_of_pos_left hpow_lt hk
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Compute factorizations of k'
  have hfac_eq : k'.factorization + (q ^ d).factorization =
      k.factorization + (p ^ d).factorization := by
    rw [← 𝒪                     hk'_pos.ne' (pow_pos hq.pos d).ne',
        ← 𝒪                     hk.ne' (pow_pos hp.pos d).ne', hk'_mul]
  have hfac_at : ∀ r : ℕ, k'.factorization r =
      if r = p then eq else if r = q then ep else k.factorization r := by
    intro r
    have hr := congrArg (fun f => f r) hfac_eq
    simp only [Finsupp.coe_add, Pi.add_apply, 𝓜                    , Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, hp.factorization, hq.factorization, Finsupp.single_apply] at hr
    by_cases hrp : r = p
    · subst hrp
      have hne : q ≠ r := hpq.ne'
      simp only [hne, ↓reduceIte, mul_zero, add_zero, mul_one] at hr
      simp only [↓reduceIte]
      omega
    · by_cases hrq : r = q
      · subst hrq
        have hne : p ≠ r := hpq.ne
        simp only [hne, ↓reduceIte, mul_zero, add_zero, mul_one] at hr
        simp only [hrp, ↓reduceIte]
        omega
      · have hne1 : q ≠ r := fun h => hrq h.symm
        have hne2 : p ≠ r := fun h => hrp h.symm
        simp only [hne1, hne2, ↓reduceIte, mul_zero, add_zero] at hr
        simp only [hrp, hrq, ↓reduceIte]
        exact hr
  -- Compare abundancy of k' and k over S = k.primeFactors ∪ k'.primeFactors ∪ {p, q}
  set S : Finset ℕ := k.primeFactors ∪ k'.primeFactors ∪ {p, q}
  have hSp : ∀ r ∈ S, r.Prime := by
    intro r hr
    simp only [S, 𝓉               , 𝓂                , 𝓋                   ] at hr
    rcases hr with ((hr | hr) | rfl | rfl)
    · exact 𝒷                             hr
    · exact 𝒷                             hr
    · exact hp
    · exact hq
  have hSk : k.primeFactors ⊆ S := by
    intro r hr; simp [S, hr]
  have hSk' : k'.primeFactors ⊆ S := by
    intro r hr; simp [S, hr]
  have hab_k := abundancy_eq_prod hk S hSk hSp
  have hab_k' := abundancy_eq_prod hk'_pos S hSk' hSp
  have hpS : p ∈ S := by simp [S]
  have hqS : q ∈ S := by simp [S]
  have hpq_ne : p ≠ q := hpq.ne
  -- Factor out p and q from the products
  set S' := (S.erase p).erase q
  have hq_erase : q ∈ S.erase p := 𝒥.mpr                ⟨hpq_ne.symm, hqS⟩
  have hprod_split : ∀ f : ℕ → ℝ,
      (∏ r ∈ S, f r) = f p * (f q * ∏ r ∈ S', f r) := by
    intro f
    rw [← 𝒯                     S f hpS, ← 𝒯                     (S.erase p) f hq_erase]
  have hrest_eq : ∏ r ∈ S', primeAbund r (k'.factorization r) =
      ∏ r ∈ S', primeAbund r (k.factorization r) := by
    refine 𝓇                 rfl fun r hr => ?_
    have hrq : r ≠ q := (𝒥.mp                hr).1
    have hrp : r ≠ p := (𝒥.mp                (𝒥.mp                hr).2).1
    rw [hfac_at r, if_neg hrp, if_neg hrq]
  have hrest_pos : 0 < ∏ r ∈ S', primeAbund r (k.factorization r) := by
    refine 𝓊               fun r hr => primeAbund_pos (hSp r ?_).two_le _
    exact 𝒢                       (𝒢                       hr)
  have hrat : primeAbund q eq / primeAbund q ep ≤ primeAbund p eq / primeAbund p ep := by
    rw [primeAbund_div_eq_prod_stepRatio hq.two_le hlt.le,
        primeAbund_div_eq_prod_stepRatio hp.two_le hlt.le]
    exact 𝒵                   (fun j _ => (stepRatio_pos hq.two_le j).le)
      (fun j _ => stepRatio_anti_prime hp.two_le hpq.le j)
  have hpair_le : primeAbund p ep * primeAbund q eq ≤ primeAbund p eq * primeAbund q ep := by
    have hp_pos := primeAbund_pos hp.two_le ep
    have hq_pos := primeAbund_pos hq.two_le ep
    rw [div_le_div_iff₀ hq_pos hp_pos] at hrat
    linarith
  have hab_le : abundancy k ≤ abundancy k' := by
    rw [hab_k, hab_k', hprod_split, hprod_split, hrest_eq,
        hfac_at p, if_pos rfl, hfac_at q, if_neg hpq_ne.symm, if_pos rfl]
    calc primeAbund p ep * (primeAbund q eq * ∏ r ∈ S', primeAbund r (k.factorization r))
        = (primeAbund p ep * primeAbund q eq) * ∏ r ∈ S', primeAbund r (k.factorization r) := by ring
      _ ≤ (primeAbund p eq * primeAbund q ep) * ∏ r ∈ S', primeAbund r (k.factorization r) :=
          mul_le_mul_of_nonneg_right hpair_le hrest_pos.le
      _ = primeAbund p eq * (primeAbund q ep * ∏ r ∈ S', primeAbund r (k.factorization r)) := by ring
  have hn_le_ab : (n : ℝ) ≤ abundancy k := by
    unfold abundancy
    rw [le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)]
    exact_mod_cast hσ
  have hn_le_ab' : (n : ℝ) ≤ abundancy k' := le_trans hn_le_ab hab_le
  have hσ' : n * k' ≤ sigma k' := by
    unfold abundancy at hn_le_ab'
    rw [le_div_iff₀ (by exact_mod_cast hk'_pos : (0 : ℝ) < k')] at hn_le_ab'
    exact_mod_cast hn_le_ab'
  exact absurd (hmin k' hk'_pos hσ') (not_le.mpr hk'_lt)

/-! ## Part 3: Fast primality check and fixed-point product bounds -/

private def smallPrimesTail : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 || n == 5 || n == 7 then true
  else if n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 then false
  else smallPrimesTail.all (fun q => decide (n ≤ q) || decide (n % q ≠ 0))

private lemma smallPrimesTail_prime : ∀ q ∈ smallPrimesTail, q.Prime := by
  decide

private lemma prime_le_96_mem (p : ℕ) (hp : p.Prime) (hle : p ≤ 96) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p ∈ smallPrimesTail := by
  have hdec : ∀ n < 97, n.Prime → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n ∈ smallPrimesTail := by
    decide
  exact hdec p (Nat.lt_succ_of_le hle) hp

private lemma isPrimeFast_iff {n : ℕ} (hn : n < 9409) :
    isPrimeFast n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrimeFast at h
    by_cases hlt : n < 2
    · rw [if_pos hlt] at h; simp at h
    · rw [if_neg hlt] at h
      by_cases h2357 : (n == 2 || n == 3 || n == 5 || n == 7) = true
      · simp only [𝓀              , beq_iff_eq] at h2357
        rcases h2357 with ((rfl | rfl) | rfl) | rfl <;> decide
      · rw [if_neg h2357] at h
        by_cases hdiv2357 : (n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0) = true
        · rw [if_pos hdiv2357] at h; simp at h
        · rw [if_neg hdiv2357] at h
          simp only [𝓀              , beq_iff_eq, not_or] at hdiv2357
          rcases hdiv2357 with ⟨⟨⟨h2, h3⟩, h5⟩, h7⟩
          rw [List.all_eq_true] at h
          by_contra hnp
          have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
          have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
          have hmf_lt_97 : n.minFac < 97 := by nlinarith
          have hmf_lt_n : n.minFac < n := by
            have hle := 𝒸             (by omega) hmf_dvd
            rcases eq_or_lt_of_le hle with heq | hlt'
            · exact absurd (heq ▸ hmf_prime) hnp
            · exact hlt'
          have hmod0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmf_dvd
          rcases prime_le_96_mem n.minFac hmf_prime (by omega) with heq | heq | heq | heq | hmem
          · rw [heq] at hmod0; exact h2 hmod0
          · rw [heq] at hmod0; exact h3 hmod0
          · rw [heq] at hmod0; exact h5 hmod0
          · rw [heq] at hmod0; exact h7 hmod0
          · have hq := h n.minFac hmem
            simp only [𝓀              , decide_eq_true_eq] at hq
            rcases hq with hle | hne
            · omega
            · exact hne hmod0
  · intro hp
    unfold isPrimeFast
    have hge2 : ¬ n < 2 := not_lt.mpr hp.two_le
    rw [if_neg hge2]
    by_cases h2357 : (n == 2 || n == 3 || n == 5 || n == 7) = true
    · rw [if_pos h2357]
    · rw [if_neg h2357]
      simp only [𝓀              , beq_iff_eq, not_or] at h2357
      rcases h2357 with ⟨⟨⟨hn2, hn3⟩, hn5⟩, hn7⟩
      have hnotdiv : ∀ q : ℕ, q.Prime → q ≠ n → n % q ≠ 0 := by
        intro q hq hne hmod
        have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
        exact hne ((𝓔                          hq hp).mp hdvd)
      have hdiv2357 : ¬ ((n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0) = true) := by
        simp only [𝓀              , beq_iff_eq, not_or]
        exact ⟨⟨⟨hnotdiv 2 (by decide) (Ne.symm hn2), hnotdiv 3 (by decide) (Ne.symm hn3)⟩,
          hnotdiv 5 (by decide) (Ne.symm hn5)⟩, hnotdiv 7 (by decide) (Ne.symm hn7)⟩
      rw [if_neg hdiv2357, List.all_eq_true]
      intro q hq
      simp only [𝓀              , decide_eq_true_eq]
      by_cases hle : n ≤ q
      · exact Or.inl hle
      · exact Or.inr (hnotdiv q (smallPrimesTail_prime q hq) (by omega))

private def scale : ℕ := 1000000000000

private lemma scale_pos : (0 : ℝ) < (scale : ℝ) := by
  unfold scale; norm_num

private def stepLo (acc p e : ℕ) : ℕ :=
  if e = 0 then acc
  else if e = 1 then (acc * (p + 1)) / p
  else (acc * (p ^ (e + 1) - 1)) / (p ^ e * (p - 1))

private def stepHi (acc p e : ℕ) : ℕ :=
  if e = 0 then acc
  else if e = 1 then (acc * (p + 1) + p - 1) / p
  else
    let d := p ^ e * (p - 1)
    (acc * (p ^ (e + 1) - 1) + d - 1) / d

private def stepLoFn (expFn : ℕ → ℕ) (acc n : ℕ) : ℕ :=
  if isPrimeFast n then stepLo acc n (expFn n) else acc

private def stepHiFn (expFn : ℕ → ℕ) (acc n : ℕ) : ℕ :=
  if isPrimeFast n then stepHi acc n (expFn n) else acc

private def loopRange (step : ℕ → ℕ → ℕ) (start : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | len + 1, acc => loopRange step (start + 1) len (step acc start)

private def loopBlocks (step : ℕ → ℕ → ℕ) (start blockLen : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | nBlocks + 1, acc =>
    loopBlocks step (start + blockLen) blockLen nBlocks (loopRange step start blockLen acc)

private lemma stepLo_le_mul {acc p e : ℕ} (hp : 2 ≤ p) :
    (stepLo acc p e : ℝ) ≤ (acc : ℝ) * primeAbund p e := by
  unfold stepLo
  split_ifs with h0 h1
  · subst h0; rw [primeAbund_zero hp, mul_one]
  · subst h1
    have hp0 : (0 : ℝ) < p := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hpa : primeAbund p 1 = ((p : ℝ) + 1) / (p : ℝ) := by
      unfold primeAbund
      field_simp [hp0.ne', hp1]
      ring
    rw [hpa, ← mul_div_assoc, le_div_iff₀ hp0]
    exact_mod_cast 𝓢                   (acc * (p + 1)) p
  · have hpe_pos : 0 < p ^ e * (p - 1) :=
      𝒹           (pow_pos (by omega) e) (𝓑                 (by omega))
    have hdiv : ((acc * (p ^ (e + 1) - 1)) / (p ^ e * (p - 1))) * (p ^ e * (p - 1)) ≤
        acc * (p ^ (e + 1) - 1) := 𝓢                   _ _
    have hdivR : (((acc * (p ^ (e + 1) - 1)) / (p ^ e * (p - 1)) : ℕ) : ℝ) *
        ((p ^ e * (p - 1) : ℕ) : ℝ) ≤ (acc : ℝ) * ((p ^ (e + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have hsub1 : ((p ^ (e + 1) - 1 : ℕ) : ℝ) = (p : ℝ) ^ (e + 1) - 1 := by
      rw [𝓐            (𝓭              (e + 1) p (by omega))]
      simp
    have hsub2 : ((p ^ e * (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ e * ((p : ℝ) - 1) := by
      rw [𝓰           , 𝓛           , 𝓐            (by omega : 1 ≤ p)]
      simp
    rw [hsub1, hsub2] at hdivR
    unfold primeAbund
    have hden_pos : (0 : ℝ) < (p : ℝ) ^ e * ((p : ℝ) - 1) := by
      rw [← hsub2]; exact_mod_cast hpe_pos
    rw [← mul_div_assoc, le_div_iff₀ hden_pos]
    exact hdivR

private lemma mul_le_stepHi {acc p e : ℕ} (hp : 2 ≤ p) :
    (acc : ℝ) * primeAbund p e ≤ (stepHi acc p e : ℝ) := by
  unfold stepHi
  split_ifs with h0 h1
  · subst h0; rw [primeAbund_zero hp, mul_one]
  · subst h1
    have hp0 : (0 : ℝ) < p := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hpa : primeAbund p 1 = ((p : ℝ) + 1) / (p : ℝ) := by
      unfold primeAbund
      field_simp [hp0.ne', hp1]
      ring
    rw [hpa, ← mul_div_assoc, div_le_iff₀ hp0]
    have hceil : acc * (p + 1) ≤ ((acc * (p + 1) + p - 1) / p) * p := by
      have hp_pos : 0 < p := by omega
      have hmod := 𝓫               (acc * (p + 1) + p - 1) p
      have hlt := 𝓲          (acc * (p + 1) + p - 1) hp_pos
      rw [𝓯           ] at hmod
      omega
    exact_mod_cast hceil
  · have hpe_pos : 0 < p ^ e * (p - 1) :=
      𝒹           (pow_pos (by omega) e) (𝓑                 (by omega))
    set d := p ^ e * (p - 1)
    have hceil : acc * (p ^ (e + 1) - 1) ≤ ((acc * (p ^ (e + 1) - 1) + d - 1) / d) * d := by
      have hmod := 𝓫               (acc * (p ^ (e + 1) - 1) + d - 1) d
      have hlt := 𝓲          (acc * (p ^ (e + 1) - 1) + d - 1) hpe_pos
      rw [𝓯           ] at hmod
      omega
    have hceilR : (acc : ℝ) * ((p ^ (e + 1) - 1 : ℕ) : ℝ) ≤
        (((acc * (p ^ (e + 1) - 1) + d - 1) / d : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast hceil
    have hsub1 : ((p ^ (e + 1) - 1 : ℕ) : ℝ) = (p : ℝ) ^ (e + 1) - 1 := by
      rw [𝓐            (𝓭              (e + 1) p (by omega))]
      simp
    have hsub2 : (d : ℝ) = (p : ℝ) ^ e * ((p : ℝ) - 1) := by
      simp only [d]
      rw [𝓰           , 𝓛           , 𝓐            (by omega : 1 ≤ p)]
      simp
    rw [hsub1, hsub2] at hceilR
    unfold primeAbund
    have hden_pos : (0 : ℝ) < (p : ℝ) ^ e * ((p : ℝ) - 1) := by
      rw [← hsub2]; exact_mod_cast hpe_pos
    rw [← mul_div_assoc, div_le_iff₀ hden_pos]
    exact hceilR

private lemma loopRange_lo_le (expFn : ℕ → ℕ) (start len acc : ℕ)
    (hbound : start + len ≤ 9409) :
    (loopRange (stepLoFn expFn) start len acc : ℝ) ≤
      (acc : ℝ) * ∏ p ∈ (𝒴          start (start + len)).filter 𝒦        ,
        primeAbund p (expFn p) := by
  induction len generalizing start acc with
  | zero =>
    simp [loopRange]
  | succ m ih =>
    simp only [loopRange]
    have hstep_bound : start + 1 + m ≤ 9409 := by omega
    have hrec := ih (start + 1) (stepLoFn expFn acc start) hstep_bound
    have hIco : 𝒴          start (start + (m + 1)) =
        insert start (𝒴          (start + 1) (start + 1 + m)) := by
      ext x
      simp only [𝓦             , 𝓂                ]
      omega
    have hnotmem : start ∉ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦         := by
      simp
    rw [hIco, 𝓙                   ]
    have hprod_nonneg : 0 ≤ ∏ p ∈ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦        ,
        primeAbund p (expFn p) := by
      refine 𝓆                  fun p hp => ?_
      exact (primeAbund_pos (𝒞.mp                 hp).2.two_le _).le
    by_cases hp : start.Prime
    · rw [if_pos hp, 𝓠                  hnotmem]
      have hfast : isPrimeFast start = true := (isPrimeFast_iff (by omega)).mpr hp
      have hst : (stepLoFn expFn acc start : ℝ) ≤ (acc : ℝ) * primeAbund start (expFn start) := by
        simp only [stepLoFn, hfast, ↓reduceIte]
        exact stepLo_le_mul hp.two_le
      calc (loopRange (stepLoFn expFn) (start + 1) m (stepLoFn expFn acc start) : ℝ)
          ≤ (stepLoFn expFn acc start : ℝ) *
              ∏ p ∈ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦        ,
                primeAbund p (expFn p) := hrec
        _ ≤ ((acc : ℝ) * primeAbund start (expFn start)) *
              ∏ p ∈ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦        ,
                primeAbund p (expFn p) :=
            mul_le_mul_of_nonneg_right hst hprod_nonneg
        _ = (acc : ℝ) * (primeAbund start (expFn start) *
              ∏ p ∈ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦        ,
                primeAbund p (expFn p)) := by ring
    · rw [if_neg hp]
      have hfast : isPrimeFast start = false := by
        cases hf : isPrimeFast start
        · rfl
        · exact absurd ((isPrimeFast_iff (by omega)).mp hf) hp
      have hst : stepLoFn expFn acc start = acc := by
        simp [stepLoFn, hfast]
      rw [hst] at hrec ⊢
      exact hrec

private lemma le_loopRange_hi (expFn : ℕ → ℕ) (start len acc : ℕ)
    (hbound : start + len ≤ 9409) :
    (acc : ℝ) * ∏ p ∈ (𝒴          start (start + len)).filter 𝒦        ,
        primeAbund p (expFn p) ≤
      (loopRange (stepHiFn expFn) start len acc : ℝ) := by
  induction len generalizing start acc with
  | zero =>
    simp [loopRange]
  | succ m ih =>
    simp only [loopRange]
    have hstep_bound : start + 1 + m ≤ 9409 := by omega
    have hrec := ih (start + 1) (stepHiFn expFn acc start) hstep_bound
    have hIco : 𝒴          start (start + (m + 1)) =
        insert start (𝒴          (start + 1) (start + 1 + m)) := by
      ext x
      simp only [𝓦             , 𝓂                ]
      omega
    have hnotmem : start ∉ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦         := by
      simp
    rw [hIco, 𝓙                   ]
    have hprod_nonneg : 0 ≤ ∏ p ∈ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦        ,
        primeAbund p (expFn p) := by
      refine 𝓆                  fun p hp => ?_
      exact (primeAbund_pos (𝒞.mp                 hp).2.two_le _).le
    by_cases hp : start.Prime
    · rw [if_pos hp, 𝓠                  hnotmem]
      have hfast : isPrimeFast start = true := (isPrimeFast_iff (by omega)).mpr hp
      have hst : (acc : ℝ) * primeAbund start (expFn start) ≤ (stepHiFn expFn acc start : ℝ) := by
        simp only [stepHiFn, hfast, ↓reduceIte]
        exact mul_le_stepHi hp.two_le
      calc (acc : ℝ) * (primeAbund start (expFn start) *
              ∏ p ∈ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦        ,
                primeAbund p (expFn p))
          = ((acc : ℝ) * primeAbund start (expFn start)) *
              ∏ p ∈ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦        ,
                primeAbund p (expFn p) := by ring
        _ ≤ (stepHiFn expFn acc start : ℝ) *
              ∏ p ∈ (𝒴          (start + 1) (start + 1 + m)).filter 𝒦        ,
                primeAbund p (expFn p) :=
            mul_le_mul_of_nonneg_right hst hprod_nonneg
        _ ≤ (loopRange (stepHiFn expFn) (start + 1) m (stepHiFn expFn acc start) : ℝ) := hrec
    · rw [if_neg hp]
      have hfast : isPrimeFast start = false := by
        cases hf : isPrimeFast start
        · rfl
        · exact absurd ((isPrimeFast_iff (by omega)).mp hf) hp
      have hst : stepHiFn expFn acc start = acc := by
        simp [stepHiFn, hfast]
      rw [hst] at hrec ⊢
      exact hrec

private lemma loopBlocks_eq_loopRange (step : ℕ → ℕ → ℕ) (start blockLen nBlocks acc : ℕ) :
    loopBlocks step start blockLen nBlocks acc =
      loopRange step start (nBlocks * blockLen) acc := by
  induction nBlocks generalizing start acc with
  | zero => simp [loopBlocks, loopRange]
  | succ k ih =>
    simp only [loopBlocks]
    rw [ih]
    have hsplit : ∀ (s a b x : ℕ),
        loopRange step (s + a) b (loopRange step s a x) = loopRange step s (a + b) x := by
      intro s a b x
      induction a generalizing s x with
      | zero => simp [loopRange]
      | succ j ihj =>
        have h1 : s + (j + 1) = (s + 1) + j := by omega
        have h2 : (j + 1) + b = (j + b) + 1 := by omega
        rw [loopRange, h1, ihj (s + 1) (step x s), h2]
        rfl
    rw [hsplit, Nat.succ_mul, Nat.add_comm]

private lemma loopBlocks_lo_le_prod (expFn : ℕ → ℕ) (nBlocks : ℕ)
    (hbound : nBlocks * 100 ≤ 9409) :
    (loopBlocks (stepLoFn expFn) 0 100 nBlocks scale : ℝ) / (scale : ℝ) ≤
      ∏ p ∈ (𝒩            (nBlocks * 100)).filter 𝒦        , primeAbund p (expFn p) := by
  rw [loopBlocks_eq_loopRange]
  have h := loopRange_lo_le expFn 0 (nBlocks * 100) scale (by omega)
  have hIco : 𝒴          0 (0 + nBlocks * 100) = 𝒩            (nBlocks * 100) := by
    ext x; simp
  rw [hIco] at h
  rw [div_le_iff₀ scale_pos]
  calc (loopRange (stepLoFn expFn) 0 (nBlocks * 100) scale : ℝ)
      ≤ (scale : ℝ) * ∏ p ∈ (𝒩            (nBlocks * 100)).filter 𝒦        ,
          primeAbund p (expFn p) := h
    _ = (∏ p ∈ (𝒩            (nBlocks * 100)).filter 𝒦        ,
          primeAbund p (expFn p)) * (scale : ℝ) := mul_comm _ _

private lemma prod_le_loopBlocks_hi (expFn : ℕ → ℕ) (nBlocks : ℕ)
    (hbound : nBlocks * 100 ≤ 9409) :
    (∏ p ∈ (𝒩            (nBlocks * 100)).filter 𝒦        , primeAbund p (expFn p)) ≤
      (loopBlocks (stepHiFn expFn) 0 100 nBlocks scale : ℝ) / (scale : ℝ) := by
  rw [loopBlocks_eq_loopRange]
  have h := le_loopRange_hi expFn 0 (nBlocks * 100) scale (by omega)
  have hIco : 𝒴          0 (0 + nBlocks * 100) = 𝒩            (nBlocks * 100) := by
    ext x; simp
  rw [hIco] at h
  rw [le_div_iff₀ scale_pos, mul_comm]
  exact h

/-- Integer constructed from an exponent function `expFn` over primes `< N`. -/
private def natFromExp (expFn : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ p ∈ (𝒩            N).filter 𝒦        , p ^ expFn p

private lemma natFromExp_pos (expFn : ℕ → ℕ) (N : ℕ) : 0 < natFromExp expFn N := by
  unfold natFromExp
  refine 𝓊               fun p hp => pow_pos (𝒞.mp                 hp).2.pos _

private lemma factorization_natFromExp (expFn : ℕ → ℕ) (N p : ℕ) :
    (natFromExp expFn N).factorization p = if p < N ∧ p.Prime then expFn p else 0 := by
  unfold natFromExp
  rw [Nat.factorization_prod (fun q hq => (pow_pos (𝒞.mp                 hq).2.pos _).ne')]
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ (𝒩            N).filter 𝒦        ,
      (q ^ expFn q).factorization p = if q = p then expFn q else 0 := by
    intro q hq
    have hqp : q.Prime := (𝒞.mp                 hq).2
    rw [𝓜                    , Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        hqp.factorization, Finsupp.single_apply]
    split_ifs <;> simp
  rw [𝓏                rfl hterm]
  by_cases hp : p < N ∧ p.Prime
  · have hmem : p ∈ (𝒩            N).filter 𝒦         :=
      𝒞.mpr                 ⟨𝒬.mpr                hp.1, hp.2⟩
    rw [if_pos hp, 𝓷                    p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro h; exact absurd hmem h
  · rw [if_neg hp]
    refine 𝓶                  fun q hq => ?_
    have hne : q ≠ p := by
      intro heq; subst heq
      have hf := 𝒞.mp                 hq
      exact hp ⟨𝒬.mp                hf.1, hf.2⟩
    simp [hne]

private lemma primeFactors_natFromExp_subset (expFn : ℕ → ℕ) (N : ℕ) :
    (natFromExp expFn N).primeFactors ⊆ (𝒩            N).filter 𝒦         := by
  intro p hp
  have h1 := 𝓅.mp                    hp
  have hfac_pos : 0 < (natFromExp expFn N).factorization p :=
    (h1.1.dvd_iff_one_le_factorization h1.2.2).mp h1.2.1
  rw [factorization_natFromExp] at hfac_pos
  split_ifs at hfac_pos with h
  · exact 𝒞.mpr                 ⟨𝒬.mpr                h.1, h.2⟩
  · omega

private lemma abundancy_natFromExp (expFn : ℕ → ℕ) (N : ℕ) :
    abundancy (natFromExp expFn N) =
      ∏ p ∈ (𝒩            N).filter 𝒦        , primeAbund p (expFn p) := by
  rw [abundancy_eq_prod (natFromExp_pos expFn N) ((𝒩            N).filter 𝒦        )
      (primeFactors_natFromExp_subset expFn N) (fun p hp => (𝒞.mp                 hp).2)]
  refine 𝓇                 rfl fun p hp => ?_
  have hf := 𝒞.mp                 hp
  rw [factorization_natFromExp, if_pos ⟨𝒬.mp                hf.1, hf.2⟩]

/-! ## Part 4: Elementary `Real.log` Padé bounds and certified log intervals -/

private lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : 𝒜        (1 + x) ≤ x := by
  have h := 𝒽                          (by linarith : (0 : ℝ) < 1 + x)
  linarith

private lemma log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 𝒜        (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := 𝒽                          (inv_pos.mpr hpos)
  rw [𝔀           ] at h
  have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
  linarith

private lemma log_one_add_ge_pade {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (2 + t) ≤ 𝒜        (1 + t) := by
  let f : ℝ → ℝ := fun x => 𝒜        (1 + x) - 2 * x / (2 + x)
  have hf0 : f 0 = 0 := by simp [f]
  have hcont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn ?_
      intro x hx; simp only [𝓈          ] at hx; linarith
    · refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
        (continuous_const.add continuous_id).continuousOn ?_
      intro x hx; simp only [𝓈          ] at hx; linarith
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt f (1 / (1 + x) - 4 / (2 + x) ^ 2) x := by
    intro x hx
    rw [interior_Ici] at hx
    simp only [𝓒          ] at hx
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => 𝒜        (1 + y)) (1 / (1 + x)) x := by
      have := h1.log (by linarith)
      simpa using this
    have h3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h4 : HasDerivAt (fun y : ℝ => 2 + y) 1 x := (hasDerivAt_id x).const_add 2
    have h5 : HasDerivAt (fun y : ℝ => 2 * y / (2 + y))
        ((2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x := h3.div h4 (by linarith)
    have h5' : HasDerivAt (fun y : ℝ => 2 * y / (2 + y)) (4 / (2 + x) ^ 2) x := by
      convert h5 using 1; ring
    exact h2.sub h5'
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · intro x hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      rw [interior_Ici] at hx
      simp only [𝓒          ] at hx
      have hpos1 : 0 < 1 + x := by linarith
      have hpos2 : 0 < (2 + x) ^ 2 := by positivity
      have heq : 1 / (1 + x) - 4 / (2 + x) ^ 2 = x ^ 2 / ((1 + x) * (2 + x) ^ 2) := by
        field_simp [hpos1.ne', hpos2.ne']
        ring
      rw [heq]
      positivity
  have hge := hmono (𝓈.mpr           le_rfl) ht ht
  simp only [hf0, f] at hge
  linarith

private lemma log_one_add_le_pade {t : ℝ} (ht : 0 ≤ t) :
    𝒜        (1 + t) ≤ t * (2 + t) / (2 * (1 + t)) := by
  let f : ℝ → ℝ := fun x => x * (2 + x) / (2 * (1 + x)) - 𝒜        (1 + x)
  have hf0 : f 0 = 0 := by simp [f]
  have hcont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div
        (continuous_id.mul (continuous_const.add continuous_id)).continuousOn
        (continuous_const.mul (continuous_const.add continuous_id)).continuousOn ?_
      intro x hx; simp only [𝓈          ] at hx; linarith
    · refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn ?_
      intro x hx; simp only [𝓈          ] at hx; linarith
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt f (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    rw [interior_Ici] at hx
    simp only [𝓒          ] at hx
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ => 𝒜        (1 + y)) (1 / (1 + x)) x := by
      simpa using h1.log (by linarith)
    have hnum : HasDerivAt (fun y : ℝ => y * (2 + y)) (1 * (2 + x) + x * 1) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_id x).const_add 2)
    have hden : HasDerivAt (fun y : ℝ => 2 * (1 + y)) (2 * 1) x := h1.const_mul 2
    have hdiv := hnum.div hden (by linarith)
    have hsub := hdiv.sub hlog
    have hval : ((1 * (2 + x) + x * 1) * (2 * (1 + x)) - x * (2 + x) * (2 * 1)) /
        (2 * (1 + x)) ^ 2 - 1 / (1 + x) = x ^ 2 / (2 * (1 + x) ^ 2) := by
      have h1x : (1 + x : ℝ) ≠ 0 := by linarith
      field_simp [h1x]
      ring
    rwa [hval] at hsub
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · intro x hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      rw [interior_Ici] at hx
      simp only [𝓒          ] at hx
      positivity
  have hge := hmono (𝓈.mpr           le_rfl) ht ht
  simp only [hf0, f] at hge
  linarith

private lemma log_sub_ge_pade {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (b - a) / (b + a) ≤ 𝒜        b - 𝒜        a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ht : 0 ≤ (b - a) / a := div_nonneg (by linarith) ha.le
  have h := log_one_add_ge_pade ht
  have h1 : 1 + (b - a) / a = b / a := by field_simp [ha.ne']; ring
  have h2a : 2 + (b - a) / a = (b + a) / a := by field_simp [ha.ne']; ring
  have h2 : 2 * ((b - a) / a) / (2 + (b - a) / a) = 2 * (b - a) / (b + a) := by
    rw [h2a]
    field_simp [ha.ne', show b + a ≠ 0 by linarith]
  rw [h2, h1, 𝓎            hb.ne' ha.ne'] at h
  exact h

private lemma log_sub_le_pade {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    𝒜        b - 𝒜        a ≤ (b - a) * (b + a) / (2 * a * b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ht : 0 ≤ (b - a) / a := div_nonneg (by linarith) ha.le
  have h := log_one_add_le_pade ht
  have h1 : 1 + (b - a) / a = b / a := by field_simp [ha.ne']; ring
  have h2a : 2 + (b - a) / a = (b + a) / a := by field_simp [ha.ne']; ring
  have h2 : ((b - a) / a) * (2 + (b - a) / a) / (2 * (1 + (b - a) / a)) =
      (b - a) * (b + a) / (2 * a * b) := by
    rw [h1, h2a]
    field_simp [ha.ne', hb.ne']
  rw [h2, h1, 𝓎            hb.ne' ha.ne'] at h
  exact h

-- Certified log intervals for the 21 primes used in endpoint checks
private lemma log_2_bounds : (0.6931471803 : ℝ) ≤ 𝒜        2 ∧ 𝒜        2 ≤ 0.6931471808 :=
  ⟨𝓿.le                 , 𝓾.le                 ⟩

private lemma log_3_bounds : (1.098611 : ℝ) ≤ 𝒜        3 ∧ 𝒜        3 ≤ 1.098614 := by
  have hlo := log_sub_ge_pade (a := (524288 : ℝ)) (b := 531441) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (524288 : ℝ)) (b := 531441) (by norm_num) (by norm_num)
  have h524 : 𝒜        524288 = 19 * 𝒜        2 := by
    rw [show (524288 : ℝ) = (2 : ℝ) ^ (19 : ℕ) by norm_num, 𝒲           ]; norm_num
  have h531 : 𝒜        531441 = 12 * 𝒜        3 := by
    rw [show (531441 : ℝ) = (3 : ℝ) ^ (12 : ℕ) by norm_num, 𝒲           ]; norm_num
  rw [h524, h531] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2]

private lemma log_5_bounds : (1.609436 : ℝ) ≤ 𝒜        5 ∧ 𝒜        5 ≤ 1.609440 := by
  have hlo := log_sub_ge_pade (a := (125 : ℝ)) (b := 128) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (125 : ℝ)) (b := 128) (by norm_num) (by norm_num)
  have h125 : 𝒜        125 = 3 * 𝒜        5 := by
    rw [show (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) by norm_num, 𝒲           ]; norm_num
  have h128 : 𝒜        128 = 7 * 𝒜        2 := by
    rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, 𝒲           ]; norm_num
  rw [h125, h128] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2]

private lemma log_7_bounds : (1.945906 : ℝ) ≤ 𝒜        7 ∧ 𝒜        7 ≤ 1.945914 := by
  have hlo := log_sub_ge_pade (a := (49 : ℝ)) (b := 50) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (49 : ℝ)) (b := 50) (by norm_num) (by norm_num)
  have h49 : 𝒜        49 = 2 * 𝒜        7 := by
    rw [show (49 : ℝ) = (7 : ℝ) ^ (2 : ℕ) by norm_num, 𝒲           ]; norm_num
  have h50 : 𝒜        50 = 𝒜        2 + 2 * 𝒜        5 := by
    rw [show (50 : ℝ) = 2 * (5 : ℝ) ^ (2 : ℕ) by norm_num,
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h49, h50] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_5_bounds.1, log_5_bounds.2]

private lemma log_11_bounds : (2.397892 : ℝ) ≤ 𝒜        11 ∧ 𝒜        11 ≤ 2.397899 := by
  have hlo := log_sub_ge_pade (a := (120 : ℝ)) (b := 121) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (120 : ℝ)) (b := 121) (by norm_num) (by norm_num)
  have h121 : 𝒜        121 = 2 * 𝒜        11 := by
    rw [show (121 : ℝ) = (11 : ℝ) ^ (2 : ℕ) by norm_num, 𝒲           ]; norm_num
  have h120 : 𝒜        120 = 3 * 𝒜        2 + 𝒜        3 + 𝒜        5 := by
    rw [show (120 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 3 * 5 by norm_num,
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h121, h120] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_5_bounds.1, log_5_bounds.2]

private lemma log_13_bounds : (2.564945 : ℝ) ≤ 𝒜        13 ∧ 𝒜        13 ≤ 2.564954 := by
  have hlo := log_sub_ge_pade (a := (168 : ℝ)) (b := 169) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (168 : ℝ)) (b := 169) (by norm_num) (by norm_num)
  have h169 : 𝒜        169 = 2 * 𝒜        13 := by
    rw [show (169 : ℝ) = (13 : ℝ) ^ (2 : ℕ) by norm_num, 𝒲           ]; norm_num
  have h168 : 𝒜        168 = 3 * 𝒜        2 + 𝒜        3 + 𝒜        7 := by
    rw [show (168 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 3 * 7 by norm_num,
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h169, h168] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_7_bounds.1, log_7_bounds.2]

private lemma log_17_bounds : (2.833206 : ℝ) ≤ 𝒜        17 ∧ 𝒜        17 ≤ 2.833222 := by
  have hlo := log_sub_ge_pade (a := (50 : ℝ)) (b := 51) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (50 : ℝ)) (b := 51) (by norm_num) (by norm_num)
  have h51 : 𝒜        51 = 𝒜        3 + 𝒜        17 := by
    rw [show (51 : ℝ) = 3 * 17 by norm_num, 𝒰            (by norm_num) (by norm_num)]
  have h50 : 𝒜        50 = 𝒜        2 + 2 * 𝒜        5 := by
    rw [show (50 : ℝ) = 2 * (5 : ℝ) ^ (2 : ℕ) by norm_num,
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h51, h50] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_5_bounds.1, log_5_bounds.2]

private lemma log_19_bounds : (2.944434 : ℝ) ≤ 𝒜        19 ∧ 𝒜        19 ≤ 2.944444 := by
  have hlo := log_sub_ge_pade (a := (95 : ℝ)) (b := 96) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (95 : ℝ)) (b := 96) (by norm_num) (by norm_num)
  have h95 : 𝒜        95 = 𝒜        5 + 𝒜        19 := by
    rw [show (95 : ℝ) = 5 * 19 by norm_num, 𝒰            (by norm_num) (by norm_num)]
  have h96 : 𝒜        96 = 5 * 𝒜        2 + 𝒜        3 := by
    rw [show (96 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * 3 by norm_num,
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h95, h96] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_5_bounds.1, log_5_bounds.2]

private lemma log_23_bounds : (3.135484 : ℝ) ≤ 𝒜        23 ∧ 𝒜        23 ≤ 3.135503 := by
  have hlo := log_sub_ge_pade (a := (69 : ℝ)) (b := 70) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (69 : ℝ)) (b := 70) (by norm_num) (by norm_num)
  have h69 : 𝒜        69 = 𝒜        3 + 𝒜        23 := by
    rw [show (69 : ℝ) = 3 * 23 by norm_num, 𝒰            (by norm_num) (by norm_num)]
  have h70 : 𝒜        70 = 𝒜        2 + 𝒜        5 + 𝒜        7 := by
    rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num,
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num)]
  rw [h69, h70] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_5_bounds.1, log_5_bounds.2, log_7_bounds.1, log_7_bounds.2]

private lemma log_29_bounds : (3.367291 : ℝ) ≤ 𝒜        29 ∧ 𝒜        29 ≤ 3.367301 := by
  have hlo := log_sub_ge_pade (a := (840 : ℝ)) (b := 841) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (840 : ℝ)) (b := 841) (by norm_num) (by norm_num)
  have h841 : 𝒜        841 = 2 * 𝒜        29 := by
    rw [show (841 : ℝ) = (29 : ℝ) ^ (2 : ℕ) by norm_num, 𝒲           ]; norm_num
  have h840 : 𝒜        840 = 3 * 𝒜        2 + 𝒜        3 + 𝒜        5 + 𝒜        7 := by
    rw [show (840 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 3 * 5 * 7 by norm_num,
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h841, h840] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_5_bounds.1, log_5_bounds.2, log_7_bounds.1, log_7_bounds.2]

private lemma log_31_bounds : (3.433980 : ℝ) ≤ 𝒜        31 ∧ 𝒜        31 ≤ 3.433991 := by
  have hlo := log_sub_ge_pade (a := (31 : ℝ)) (b := 32) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (31 : ℝ)) (b := 32) (by norm_num) (by norm_num)
  have h32 : 𝒜        32 = 5 * 𝒜        2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, 𝒲           ]; norm_num
  rw [h32] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2]

private lemma log_83_bounds : (4.418833 : ℝ) ≤ 𝒜        83 ∧ 𝒜        83 ≤ 4.418848 := by
  have hlo := log_sub_ge_pade (a := (83 : ℝ)) (b := 84) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (83 : ℝ)) (b := 84) (by norm_num) (by norm_num)
  have h84 : 𝒜        84 = 2 * 𝒜        2 + 𝒜        3 + 𝒜        7 := by
    rw [show (84 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 * 7 by norm_num,
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h84] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_7_bounds.1, log_7_bounds.2]

private lemma log_89_bounds : (4.488630 : ℝ) ≤ 𝒜        89 ∧ 𝒜        89 ≤ 4.488643 := by
  have hlo := log_sub_ge_pade (a := (89 : ℝ)) (b := 90) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (89 : ℝ)) (b := 90) (by norm_num) (by norm_num)
  have h90 : 𝒜        90 = 𝒜        2 + 2 * 𝒜        3 + 𝒜        5 := by
    rw [show (90 : ℝ) = 2 * (3 : ℝ) ^ (2 : ℕ) * 5 by norm_num,
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h90] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_5_bounds.1, log_5_bounds.2]

private lemma log_97_bounds : (4.574708 : ℝ) ≤ 𝒜        97 ∧ 𝒜        97 ≤ 4.574714 := by
  have hlo := log_sub_ge_pade (a := (96 : ℝ)) (b := 97) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (96 : ℝ)) (b := 97) (by norm_num) (by norm_num)
  have h96 : 𝒜        96 = 5 * 𝒜        2 + 𝒜        3 := by
    rw [show (96 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * 3 by norm_num,
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h96] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2]

private lemma log_113_bounds : (4.727382 : ℝ) ≤ 𝒜        113 ∧ 𝒜        113 ≤ 4.727393 := by
  have hlo := log_sub_ge_pade (a := (112 : ℝ)) (b := 113) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (112 : ℝ)) (b := 113) (by norm_num) (by norm_num)
  have h112 : 𝒜        112 = 4 * 𝒜        2 + 𝒜        7 := by
    rw [show (112 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 7 by norm_num,
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h112] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_7_bounds.1, log_7_bounds.2]

private lemma log_127_bounds : (4.844186 : ℝ) ≤ 𝒜        127 ∧ 𝒜        127 ≤ 4.844189 := by
  have hlo := log_sub_ge_pade (a := (127 : ℝ)) (b := 128) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (127 : ℝ)) (b := 128) (by norm_num) (by norm_num)
  have h128 : 𝒜        128 = 7 * 𝒜        2 := by
    rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, 𝒲           ]; norm_num
  rw [h128] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2]

private lemma log_131_bounds : (4.875191 : ℝ) ≤ 𝒜        131 ∧ 𝒜        131 ≤ 4.875204 := by
  have hlo := log_sub_ge_pade (a := (131 : ℝ)) (b := 132) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (131 : ℝ)) (b := 132) (by norm_num) (by norm_num)
  have h132 : 𝒜        132 = 2 * 𝒜        2 + 𝒜        3 + 𝒜        11 := by
    rw [show (132 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 * 11 by norm_num,
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h132] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_11_bounds.1, log_11_bounds.2]

private lemma log_4567_bounds : (8.426602 : ℝ) ≤ 𝒜        4567 ∧ 𝒜        4567 ≤ 8.426622 := by
  have hlo := log_sub_ge_pade (a := (4560 : ℝ)) (b := 4567) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (4560 : ℝ)) (b := 4567) (by norm_num) (by norm_num)
  have h4560 : 𝒜        4560 = 4 * 𝒜        2 + 𝒜        3 + 𝒜        5 + 𝒜        19 := by
    rw [show (4560 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 3 * 5 * 19 by norm_num,
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h4560] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_3_bounds.1, log_3_bounds.2,
    log_5_bounds.1, log_5_bounds.2, log_19_bounds.1, log_19_bounds.2]

private lemma log_4583_bounds : (8.430098 : ℝ) ≤ 𝒜        4583 ∧ 𝒜        4583 ≤ 8.430121 := by
  have hlo := log_sub_ge_pade (a := (4567 : ℝ)) (b := 4583) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (4567 : ℝ)) (b := 4583) (by norm_num) (by norm_num)
  norm_num at hlo hhi
  constructor <;> linarith [log_4567_bounds.1, log_4567_bounds.2]

private lemma log_8011_bounds : (8.988558 : ℝ) ≤ 𝒜        8011 ∧ 𝒜        8011 ≤ 8.988585 := by
  have hlo := log_sub_ge_pade (a := (8008 : ℝ)) (b := 8011) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (8008 : ℝ)) (b := 8011) (by norm_num) (by norm_num)
  have h8008 : 𝒜        8008 = 3 * 𝒜        2 + 𝒜        7 + 𝒜        11 + 𝒜        13 := by
    rw [show (8008 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 7 * 11 * 13 by norm_num,
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num),
        𝒰            (by norm_num) (by norm_num), 𝒲           ]; norm_num
  rw [h8008] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [log_2_bounds.1, log_2_bounds.2, log_7_bounds.1, log_7_bounds.2,
    log_11_bounds.1, log_11_bounds.2, log_13_bounds.1, log_13_bounds.2]

private lemma log_8017_bounds : (8.989305 : ℝ) ≤ 𝒜        8017 ∧ 𝒜        8017 ≤ 8.989335 := by
  have hlo := log_sub_ge_pade (a := (8011 : ℝ)) (b := 8017) (by norm_num) (by norm_num)
  have hhi := log_sub_le_pade (a := (8011 : ℝ)) (b := 8017) (by norm_num) (by norm_num)
  norm_num at hlo hhi
  constructor <;> linarith [log_8011_bounds.1, log_8011_bounds.2]

/-! ## Part 5: Generic Lagrangian duality framework -/

/-- Per-prime Lagrangian potential `e * log p - M * log(primeAbund p e)`. -/
private noncomputable def phi (M p e : ℕ) : ℝ :=
  (e : ℝ) * 𝒜        p - (M : ℝ) * 𝒜        (primeAbund p e)

/-- Incremental Lagrangian cost of increasing exponent from `e` to `e + 1`. -/
private noncomputable def costUp (M p e : ℕ) : ℝ :=
  𝒜        p - (M : ℝ) * 𝒜        (stepRatio p e)

/-- Incremental Lagrangian cost of decreasing exponent from `e` to `e - 1` (for `e ≥ 1`). -/
private noncomputable def costDown (M p e : ℕ) : ℝ :=
  (M : ℝ) * 𝒜        (stepRatio p (e - 1)) - 𝒜        p

private lemma phi_succ_sub {M p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    phi M p (e + 1) - phi M p e = costUp M p e := by
  unfold phi costUp
  rw [primeAbund_succ hp, 𝒰            (primeAbund_pos hp e).ne' (stepRatio_pos hp e).ne']
  push_cast
  ring

private lemma phi_sub_succ {M p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    phi M p e - phi M p (e + 1) = costDown M p (e + 1) := by
  unfold costDown
  simp only [Nat.add_sub_cancel]
  have h := phi_succ_sub (M := M) hp e
  unfold costUp at h
  linarith

private lemma costUp_mono_exp {M p : ℕ} (hp : 2 ≤ p) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    costUp M p e₁ ≤ costUp M p e₂ := by
  unfold costUp
  have hlog : 𝒜        (stepRatio p e₂) ≤ 𝒜        (stepRatio p e₁) :=
    𝒶               (stepRatio_pos hp e₂) (stepRatio_anti_exp hp h)
  have hM : (0 : ℝ) ≤ M := 𝒻               M
  nlinarith

private lemma costDown_anti_exp {M p : ℕ} (hp : 2 ≤ p) {e₁ e₂ : ℕ} (_ : 1 ≤ e₁) (h : e₁ ≤ e₂) :
    costDown M p e₂ ≤ costDown M p e₁ := by
  unfold costDown
  have hlog : 𝒜        (stepRatio p (e₂ - 1)) ≤ 𝒜        (stepRatio p (e₁ - 1)) :=
    𝒶               (stepRatio_pos hp (e₂ - 1)) (stepRatio_anti_exp hp (Nat.sub_le_sub_right h 1))
  have hM : (0 : ℝ) ≤ M := 𝒻               M
  nlinarith

private lemma costUp_mono_prime {M p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (e : ℕ) :
    costUp M p e ≤ costUp M q e := by
  have hq : 2 ≤ q := le_trans hp hpq
  unfold costUp
  have hlogp : 𝒜        (p : ℝ) ≤ 𝒜        (q : ℝ) :=
    𝒶               (by positivity) (by exact_mod_cast hpq)
  have hlogs : 𝒜        (stepRatio q e) ≤ 𝒜        (stepRatio p e) :=
    𝒶               (stepRatio_pos hq e) (stepRatio_anti_prime hp hpq e)
  have hM : (0 : ℝ) ≤ M := 𝒻               M
  nlinarith

private lemma costDown_anti_prime {M p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (e : ℕ) :
    costDown M q e ≤ costDown M p e := by
  have hq : 2 ≤ q := le_trans hp hpq
  unfold costDown
  have hlogp : 𝒜        (p : ℝ) ≤ 𝒜        (q : ℝ) :=
    𝒶               (by positivity) (by exact_mod_cast hpq)
  have hlogs : 𝒜        (stepRatio q (e - 1)) ≤ 𝒜        (stepRatio p (e - 1)) :=
    𝒶               (stepRatio_pos hq (e - 1)) (stepRatio_anti_prime hp hpq (e - 1))
  have hM : (0 : ℝ) ≤ M := 𝒻               M
  nlinarith

/-- Lower bound helper for `costUp M p e` via `log(1 + x) ≤ x`. -/
private lemma costUp_ge_of_bound {M p e : ℕ} (hp : 2 ≤ p) {L C : ℝ}
    (hL : L ≤ 𝒜        (p : ℝ))
    (hC : C ≤ L - (M : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (e + 1) - 1)))) :
    C ≤ costUp M p e := by
  unfold costUp
  rw [stepRatio_eq_one_add hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpe1 : (1 : ℝ) < (p : ℝ) ^ (e + 1) := one_lt_pow₀ (by linarith) (𝓃                e)
  have hx : 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (e + 1) - 1)) := by
    apply div_nonneg <;> nlinarith
  have hlog := log_one_add_le hx
  have hM : (0 : ℝ) ≤ M := 𝒻               M
  nlinarith

/-- Lower bound helper for `costDown M p e` via `x / (1 + x) ≤ log(1 + x)`. -/
private lemma costDown_ge_of_bound {M p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) {U C : ℝ}
    (hU : 𝒜        (p : ℝ) ≤ U)
    (hC : C ≤ (M : ℝ) * ((((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ e - 1))) /
        (1 + ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ e - 1)))) - U) :
    C ≤ costDown M p e := by
  unfold costDown
  have he1 : e - 1 + 1 = e := 𝓍                  he
  rw [stepRatio_eq_one_add hp, he1]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpe : (1 : ℝ) < (p : ℝ) ^ e := one_lt_pow₀ (by linarith) (by omega)
  have hx : 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ e - 1)) := by
    apply div_nonneg <;> nlinarith
  have hlog := log_one_add_ge hx
  have hM : (0 : ℝ) ≤ M := 𝒻               M
  nlinarith

private lemma phi_sub_ge_of_ge {M p c e : ℕ} (hp : 2 ≤ p)
    (hup : 0 ≤ costUp M p c) (hce : c ≤ e) :
    0 ≤ phi M p e - phi M p c := by
  induction hce with
  | refl => simp
  | @step m hm ih =>
    have hstep : 0 ≤ phi M p (m + 1) - phi M p m := by
      rw [phi_succ_sub hp]
      exact le_trans hup (costUp_mono_exp hp hm)
    linarith

private lemma phi_sub_ge_of_le {M p c e : ℕ} (hp : 2 ≤ p)
    (hdn : c = 0 ∨ 0 ≤ costDown M p c) (hec : e ≤ c) :
    0 ≤ phi M p e - phi M p c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hec
  induction d with
  | zero => simp
  | succ k ih =>
    rcases hdn with h0 | hdn'
    · omega
    · have hstep : 0 ≤ phi M p (e + k) - phi M p (e + k + 1) := by
        rw [phi_sub_succ hp]
        exact le_trans hdn' (costDown_anti_exp hp (by omega) (by omega))
      have ih' : 0 ≤ phi M p e - phi M p (e + k) := by
        apply ih _ (Nat.le_add_right e k)
        by_cases hek : e + k = 0
        · exact Or.inl hek
        · right
          exact le_trans hdn' (costDown_anti_exp hp (by omega) (by omega))
      have hassoc : e + (k + 1) = e + k + 1 := by omega
      rw [hassoc]
      linarith

private lemma phi_sub_nonneg {M p c e : ℕ} (hp : 2 ≤ p)
    (hup : 0 ≤ costUp M p c) (hdn : c = 0 ∨ 0 ≤ costDown M p c) :
    0 ≤ phi M p e - phi M p c := by
  rcases le_total c e with hce | hec
  · exact phi_sub_ge_of_ge hp hup hce
  · exact phi_sub_ge_of_le hp hdn hec

private lemma phi_sub_ge_costUp {M p c e : ℕ} (hp : 2 ≤ p)
    (hup : 0 ≤ costUp M p c) (hce : c + 1 ≤ e) :
    costUp M p c ≤ phi M p e - phi M p c := by
  have h1 : phi M p (c + 1) - phi M p c = costUp M p c := phi_succ_sub hp c
  have h2 : 0 ≤ phi M p e - phi M p (c + 1) :=
    phi_sub_ge_of_ge hp (le_trans hup (costUp_mono_exp hp (Nat.le_succ c))) hce
  linarith

private lemma phi_sub_ge_costUp_two {M p c e : ℕ} (hp : 2 ≤ p)
    (hup : 0 ≤ costUp M p c) (hce : c + 2 ≤ e) :
    costUp M p c + costUp M p (c + 1) ≤ phi M p e - phi M p c := by
  have h1 : phi M p (c + 1) - phi M p c = costUp M p c := phi_succ_sub hp c
  have h2 : phi M p (c + 2) - phi M p (c + 1) = costUp M p (c + 1) := phi_succ_sub hp (c + 1)
  have h3 : 0 ≤ phi M p e - phi M p (c + 2) :=
    phi_sub_ge_of_ge hp (le_trans hup (costUp_mono_exp hp (by omega))) hce
  linarith

private lemma phi_sub_ge_costDown {M p c e : ℕ} (hp : 2 ≤ p)
    (hdn : 0 ≤ costDown M p c) (hec : e + 1 ≤ c) :
    costDown M p c ≤ phi M p e - phi M p c := by
  have hc1 : 1 ≤ c := by omega
  have h1 : phi M p (c - 1) - phi M p c = costDown M p c := by
    have := phi_sub_succ (M := M) hp (c - 1)
    rwa [𝓍                  hc1] at this
  have h2 : 0 ≤ phi M p e - phi M p (c - 1) := by
    apply phi_sub_ge_of_le hp _ (by omega)
    by_cases hcm : c - 1 = 0
    · exact Or.inl hcm
    · right
      exact le_trans hdn (costDown_anti_exp hp (by omega) (by omega))
  linarith

private lemma phi_sub_ge_costDown_two {M p c e : ℕ} (hp : 2 ≤ p)
    (hdn : 0 ≤ costDown M p c) (hec : e + 2 ≤ c) :
    costDown M p c + costDown M p (c - 1) ≤ phi M p e - phi M p c := by
  have hc2 : 2 ≤ c := by omega
  have h1 : phi M p (c - 1) - phi M p c = costDown M p c := by
    have := phi_sub_succ (M := M) hp (c - 1)
    rwa [𝓍                  (by omega : 1 ≤ c)] at this
  have h2 : phi M p (c - 2) - phi M p (c - 1) = costDown M p (c - 1) := by
    have := phi_sub_succ (M := M) hp (c - 2)
    rwa [show c - 2 + 1 = c - 1 by omega] at this
  have h3 : 0 ≤ phi M p e - phi M p (c - 2) := by
    apply phi_sub_ge_of_le hp _ (by omega)
    by_cases hcm : c - 2 = 0
    · exact Or.inl hcm
    · right
      exact le_trans hdn (costDown_anti_exp hp (by omega) (by omega))
  linarith

private lemma sum_phi_eq_lagrangian {M k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS : k.primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, phi M p (k.factorization p) =
      𝒜        (k : ℝ) - (M : ℝ) * 𝒜        (abundancy k) := by
  have hlogk : 𝒜        (k : ℝ) = ∑ p ∈ S, (k.factorization p : ℝ) * 𝒜        (p : ℝ) := by
    conv_lhs => rw [← prod_prime_pow_factorization hk S hS]
    rw [Nat.cast_prod]
    simp_rw [𝓛           ]
    rw [𝓬             (fun p hp => (pow_pos (𝒾.mpr            (hSp p hp).pos) _).ne')]
    refine 𝓏                rfl fun p _ => 𝒲            _ _
  have hlogab : 𝒜        (abundancy k) = ∑ p ∈ S, 𝒜        (primeAbund p (k.factorization p)) := by
    rw [abundancy_eq_prod hk S hS hSp,
        𝓬             (fun p hp => (primeAbund_pos (hSp p hp).two_le _).ne')]
  rw [hlogk, hlogab, 𝓽             , ← 𝓖                     ]
  rfl

private lemma lagrangian_gap_bound {M n k k₀ N : ℕ} {c : ℕ → ℕ}
    (hk : 0 < k) (hn : 0 < n) (hk_le : k ≤ k₀) (hσ : n * k ≤ sigma k)
    (hc_zero : ∀ p : ℕ, N ≤ p → c p = 0) :
    let CA := natFromExp c N
    let S := k.primeFactors ∪ (𝒩            N).filter 𝒦        
    ∑ p ∈ S, (phi M p (k.factorization p) - phi M p (c p)) ≤
      (𝒜        (k₀ : ℝ) - 𝒜        (CA : ℝ)) +
        (M : ℝ) * (𝒜        (abundancy CA) - 𝒜        (n : ℝ)) := by
  intro CA S
  have hSp : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases 𝓉.mp                hp with h1 | h2
    · exact 𝒷                             h1
    · exact (𝒞.mp                 h2).2
  have hSk : k.primeFactors ⊆ S := 𝓹                       
  have hSCA : CA.primeFactors ⊆ S :=
    (primeFactors_natFromExp_subset c N).trans 𝓸                        
  have hCA_pos : 0 < CA := natFromExp_pos c N
  have hfac_CA : ∀ p ∈ S, CA.factorization p = c p := by
    intro p hp
    rw [factorization_natFromExp]
    by_cases hlt : p < N
    · rw [if_pos ⟨hlt, hSp p hp⟩]
    · rw [if_neg (fun h => hlt h.1), hc_zero p (not_lt.mp hlt)]
  have hsum_k := sum_phi_eq_lagrangian (M := M) hk S hSk hSp
  have hsum_CA := sum_phi_eq_lagrangian (M := M) hCA_pos S hSCA hSp
  have hsum_eq : ∑ p ∈ S, (phi M p (k.factorization p) - phi M p (c p)) =
      (𝒜        (k : ℝ) - 𝒜        (CA : ℝ)) -
        (M : ℝ) * (𝒜        (abundancy k) - 𝒜        (abundancy CA)) := by
    rw [𝓖                     , hsum_k]
    have h2 : ∑ p ∈ S, phi M p (c p) = ∑ p ∈ S, phi M p (CA.factorization p) :=
      𝓏                rfl fun p hp => by rw [hfac_CA p hp]
    rw [h2, hsum_CA]
    ring
  rw [hsum_eq]
  have hlogk_le : 𝒜        (k : ℝ) ≤ 𝒜        (k₀ : ℝ) :=
    𝒶               (by exact_mod_cast hk) (by exact_mod_cast hk_le)
  have hlogab_ge : 𝒜        (n : ℝ) ≤ 𝒜        (abundancy k) := by
    refine 𝒶               (by exact_mod_cast hn) ?_
    unfold abundancy
    rw [le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)]
    exact_mod_cast hσ
  have hM : (0 : ℝ) ≤ M := 𝒻               M
  nlinarith

/-! ## Part 6: Proof that `2 ^ 15 ∣ a 15` -/

private def c15 (p : ℕ) : ℕ :=
  if p = 2 then 14
  else if p = 3 then 9
  else if p = 5 then 6
  else if p = 7 then 5
  else if p ≤ 19 then 3
  else if p ≤ 89 then 2
  else if p ≤ 4567 then 1
  else 0

private def k15Exp (p : ℕ) : ℕ :=
  if p = 2 then 15
  else if p = 3 then 8
  else if p = 7 then 4
  else c15 p

private lemma k15_lo_cert :
    15 * scale ≤ loopBlocks (stepLoFn k15Exp) 0 100 46 scale := by
  decide +kernel

private lemma ca15_hi_cert :
    loopBlocks (stepHiFn c15) 0 100 46 scale ≤ 15001059752610 := by
  decide +kernel

private lemma abundancy_ge_of_mul_le {n k : ℕ} (hk : 0 < k) (hσ : n * k ≤ sigma k) :
    (n : ℝ) ≤ abundancy k := by
  unfold abundancy
  rw [le_div_iff₀ (𝒾.mpr            hk)]
  exact_mod_cast hσ

private lemma lt_contradiction_of_mul {a b c d e f : ℕ}
    (h1 : a ≤ b) (h2 : c * d ≤ a * e) (h3 : b * f = c * 2) (hb : 0 < b)
    (hcoeff : 2 * e < f * d) : False := by
  nlinarith

private lemma lt_contradiction_of_mul1 {a b c e f : ℕ}
    (h1 : a ≤ b) (h2 : c ≤ a * e) (h3 : b * f = c * 2) (hb : 0 < b)
    (hcoeff : 2 * e < f) : False := by
  nlinarith

private lemma lt_contradiction_double {a b c : ℕ}
    (h1 : a ≤ b) (h2 : c ≤ a) (h3 : b * 2 = c) (hb : 0 < b) : False := by
  omega

private lemma fac_9345_at {p : ℕ} (hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 89) :
    (3 * 5 * 7 * 89 : ℕ).factorization p = 1 := by
  rw [𝒪                     (by decide) (by decide),
      𝒪                     (by decide) (by decide),
      𝒪                     (by decide) (by decide),
      Finsupp.coe_add, Finsupp.coe_add, Finsupp.coe_add,
      Pi.add_apply, Pi.add_apply, Pi.add_apply,
      (by decide : 𝒦         3).factorization, (by decide : 𝒦         5).factorization,
      (by decide : 𝒦         7).factorization, (by decide : 𝒦         89).factorization,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  rcases hp with rfl | rfl | rfl | rfl <;> decide

private lemma nat_eq_of_factorization_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ p : ℕ, m.factorization p = n.factorization p) : m = n :=
  Nat.dvd_antisymm
    ((𝒱                            hm hn).mp (fun p => (h p).le))
    ((𝒱                            hn hm).mp (fun p => (h p).ge))

private def CA15 : ℕ := natFromExp c15 4600
private def K15 : ℕ := natFromExp k15Exp 4600

private lemma CA15_pos : 0 < CA15 := natFromExp_pos c15 4600
private lemma K15_pos : 0 < K15 := natFromExp_pos k15Exp 4600
private lemma CA15_factorization (p : ℕ) :
    CA15.factorization p = if p < 4600 ∧ p.Prime then c15 p else 0 :=
  factorization_natFromExp c15 4600 p
private lemma K15_factorization (p : ℕ) :
    K15.factorization p = if p < 4600 ∧ p.Prime then k15Exp p else 0 :=
  factorization_natFromExp k15Exp 4600 p
private lemma CA15_abundancy :
    abundancy CA15 = ∏ p ∈ (𝒩            4600).filter 𝒦        , primeAbund p (c15 p) :=
  abundancy_natFromExp c15 4600
private lemma K15_abundancy :
    abundancy K15 = ∏ p ∈ (𝒩            4600).filter 𝒦        , primeAbund p (k15Exp p) :=
  abundancy_natFromExp k15Exp 4600

private lemma K15_valid : 0 < K15 ∧ 15 * K15 ≤ sigma K15 := by
  refine ⟨K15_pos, ?_⟩
  have hlo := loopBlocks_lo_le_prod k15Exp 46 (by decide)
  have hcert : (15 : ℝ) ≤ (loopBlocks (stepLoFn k15Exp) 0 100 46 scale : ℝ) / (scale : ℝ) := by
    rw [le_div_iff₀ scale_pos]
    exact_mod_cast k15_lo_cert
  have hab : (15 : ℝ) ≤ abundancy K15 := by
    rw [K15_abundancy]
    exact le_trans hcert hlo
  unfold abundancy at hab
  rw [le_div_iff₀ (𝒾.mpr            K15_pos)] at hab
  exact_mod_cast hab

private lemma CA15_abundancy_le : abundancy CA15 ≤ (15001059752610 : ℝ) / (scale : ℝ) := by
  rw [CA15_abundancy]
  have hhi := prod_le_loopBlocks_hi c15 46 (by decide)
  have hcert : (loopBlocks (stepHiFn c15) 0 100 46 scale : ℝ) / (scale : ℝ) ≤
      (15001059752610 : ℝ) / (scale : ℝ) := by
    apply div_le_div_of_nonneg_right _ scale_pos.le
    exact_mod_cast ca15_hi_cert
  exact le_trans hhi hcert

private lemma K15_mul_21 : K15 * 21 = CA15 * 2 := by
  refine nat_eq_of_factorization_eq (𝒳               K15_pos.ne' (by decide))
    (𝒳               CA15_pos.ne' (by decide)) ?_
  intro p
  rw [𝒪                     K15_pos.ne' (by decide),
      𝒪                     CA15_pos.ne' (by decide),
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      K15_factorization, CA15_factorization]
  have h21 : (21 : ℕ) = 3 * 7 := by norm_num
  rw [h21, 𝒪                     (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
      (by decide : 𝒦         2).factorization, (by decide : 𝒦         3).factorization,
      (by decide : 𝒦         7).factorization,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hp : p < 4600 ∧ p.Prime
  · rw [if_pos hp, if_pos hp]
    unfold k15Exp c15
    by_cases h2 : p = 2
    · subst h2; norm_num
    · by_cases h3 : p = 3
      · subst h3; norm_num
      · by_cases h7 : p = 7
        · subst h7; norm_num
        · simp [h2, h3, h7, Ne.symm h2, Ne.symm h3, Ne.symm h7]
  · rw [if_neg hp, if_neg hp]
    have h2 : 2 ≠ p := fun h => hp ⟨by omega, by subst h; decide⟩
    have h3 : 3 ≠ p := fun h => hp ⟨by omega, by subst h; decide⟩
    have h7 : 7 ≠ p := fun h => hp ⟨by omega, by subst h; decide⟩
    simp [h2, h3, h7]

private lemma gap15_lt :
    (𝒜        (K15 : ℝ) - 𝒜        (CA15 : ℝ)) +
      (38550 : ℝ) * (𝒜        (abundancy CA15) - 𝒜        15) < 0.375 := by
  have hK15_pos : (0 : ℝ) < K15 := 𝒾.mpr            K15_pos
  have hCA15_pos : (0 : ℝ) < CA15 := 𝒾.mpr            CA15_pos
  have hlog_ratio : 𝒜        (K15 : ℝ) - 𝒜        (CA15 : ℝ) =
      𝒜        2 - 𝒜        3 - 𝒜        7 := by
    have hmul : (K15 : ℝ) * 21 = (CA15 : ℝ) * 2 := by exact_mod_cast K15_mul_21
    have h1 := congrArg 𝒜        hmul
    rw [𝒰            hK15_pos.ne' (by norm_num),
        𝒰            hCA15_pos.ne' (by norm_num),
        show (21 : ℝ) = 3 * 7 by norm_num, 𝒰            (by norm_num) (by norm_num)] at h1
    linarith
  have hCA_ab_pos : 0 < abundancy CA15 := by
    rw [CA15_abundancy]
    exact 𝓊               fun p hp => primeAbund_pos (𝒞.mp                 hp).2.two_le _
  have hlog_ex : 𝒜        (abundancy CA15) - 𝒜        15 ≤
      (15001059752610 / (15 * (scale : ℝ))) - 1 := by
    rw [← 𝓎            hCA_ab_pos.ne' (by norm_num)]
    have hdiv_le : abundancy CA15 / 15 ≤ 15001059752610 / (15 * (scale : ℝ)) := by
      have h := CA15_abundancy_le
      have hs : (0 : ℝ) < scale := scale_pos
      rw [div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) hs)]
      rw [le_div_iff₀ hs] at h
      linarith
    calc 𝒜        (abundancy CA15 / 15)
        ≤ 𝒜        (15001059752610 / (15 * (scale : ℝ))) :=
          𝒶               (div_pos hCA_ab_pos (by norm_num)) hdiv_le
      _ ≤ 15001059752610 / (15 * (scale : ℝ)) - 1 :=
          𝒽                          (by unfold scale; norm_num)
  rw [hlog_ratio]
  unfold scale at hlog_ex
  linarith [log_2_bounds.2, log_3_bounds.1, log_7_bounds.1]

-- Individual costUp / costDown lower bounds for M = 38550
private lemma c15_up_2 : (0 : ℝ) ≤ costUp 38550 2 14 :=
  costUp_ge_of_bound (by decide) log_2_bounds.1 (by norm_num)
private lemma c15_dn_2 : (0.375 : ℝ) ≤ costDown 38550 2 14 :=
  costDown_ge_of_bound (by decide) (by decide) log_2_bounds.2 (by norm_num)
private lemma c15_up_3 : (0.375 : ℝ) ≤ costUp 38550 3 9 :=
  costUp_ge_of_bound (by decide) log_3_bounds.1 (by norm_num)
private lemma c15_dn_3 : (0.206 : ℝ) ≤ costDown 38550 3 9 :=
  costDown_ge_of_bound (by decide) (by decide) log_3_bounds.2 (by norm_num)
private lemma c15_dn_3_8 : (0.375 : ℝ) ≤ costDown 38550 3 8 :=
  costDown_ge_of_bound (by decide) (by decide) log_3_bounds.2 (by norm_num)
private lemma c15_up_5 : (0.375 : ℝ) ≤ costUp 38550 5 6 :=
  costUp_ge_of_bound (by decide) log_5_bounds.1 (by norm_num)
private lemma c15_dn_5 : (0.363 : ℝ) ≤ costDown 38550 5 6 :=
  costDown_ge_of_bound (by decide) (by decide) log_5_bounds.2 (by norm_num)
private lemma c15_dn_5_5 : (0.375 : ℝ) ≤ costDown 38550 5 5 :=
  costDown_ge_of_bound (by decide) (by decide) log_5_bounds.2 (by norm_num)
private lemma c15_up_7 : (0.375 : ℝ) ≤ costUp 38550 7 5 :=
  costUp_ge_of_bound (by decide) log_7_bounds.1 (by norm_num)
private lemma c15_dn_7 : (0.019 : ℝ) ≤ costDown 38550 7 5 :=
  costDown_ge_of_bound (by decide) (by decide) log_7_bounds.2 (by norm_num)
private lemma c15_dn_7_4 : (0.375 : ℝ) ≤ costDown 38550 7 4 :=
  costDown_ge_of_bound (by decide) (by decide) log_7_bounds.2 (by norm_num)
private lemma c15_up_11 : (0 : ℝ) ≤ costUp 38550 11 3 :=
  costUp_ge_of_bound (by decide) log_11_bounds.1 (by norm_num)
private lemma c15_up_11_4 : (0.375 : ℝ) ≤ costUp 38550 11 4 :=
  costUp_ge_of_bound (by decide) log_11_bounds.1 (by norm_num)
private lemma c15_up_13 : (0.375 : ℝ) ≤ costUp 38550 13 3 :=
  costUp_ge_of_bound (by decide) log_13_bounds.1 (by norm_num)
private lemma c15_dn_19 : (0.375 : ℝ) ≤ costDown 38550 19 3 :=
  costDown_ge_of_bound (by decide) (by decide) log_19_bounds.2 (by norm_num)
private lemma c15_up_23 : (0.103 : ℝ) ≤ costUp 38550 23 2 :=
  costUp_ge_of_bound (by decide) log_23_bounds.1 (by norm_num)
private lemma c15_up_23_3 : (0.375 : ℝ) ≤ costUp 38550 23 3 :=
  costUp_ge_of_bound (by decide) log_23_bounds.1 (by norm_num)
private lemma c15_up_29 : (0.375 : ℝ) ≤ costUp 38550 29 2 :=
  costUp_ge_of_bound (by decide) log_29_bounds.1 (by norm_num)
private lemma c15_dn_83 : (0.375 : ℝ) ≤ costDown 38550 83 2 :=
  costDown_ge_of_bound (by decide) (by decide) log_83_bounds.2 (by norm_num)
private lemma c15_dn_89 : (0.322 : ℝ) ≤ costDown 38550 89 2 :=
  costDown_ge_of_bound (by decide) (by decide) log_89_bounds.2 (by norm_num)
private lemma c15_dn_89_1 : (0.375 : ℝ) ≤ costDown 38550 89 1 :=
  costDown_ge_of_bound (by decide) (by decide) log_89_bounds.2 (by norm_num)
private lemma c15_up_97 : (0.375 : ℝ) ≤ costUp 38550 97 1 :=
  costUp_ge_of_bound (by decide) log_97_bounds.1 (by norm_num)
private lemma c15_dn_4567 : (0 : ℝ) ≤ costDown 38550 4567 1 :=
  costDown_ge_of_bound (by decide) (by decide) log_4567_bounds.2 (by norm_num)
private lemma c15_up_4583 : (0 : ℝ) ≤ costUp 38550 4583 0 :=
  costUp_ge_of_bound (by decide) log_4583_bounds.1 (by norm_num)

private lemma no_prime_4568_4582 : ∀ p : ℕ, 4567 < p → p < 4583 → ¬ p.Prime := by
  intro p h1 h2 hp
  have hf : isPrimeFast p = true := (isPrimeFast_iff (by omega)).mpr hp
  have hdec : ∀ d < 15, isPrimeFast (4568 + d) = false := by decide
  have h0 := hdec (p - 4568) (by omega)
  rw [show 4568 + (p - 4568) = p by omega] at h0
  rw [hf] at h0
  exact 𝓧                h0

private lemma no_prime_20_22 : ∀ p : ℕ, 19 < p → p < 23 → ¬ p.Prime := by
  intro p h1 h2; have hdec : ∀ d < 3, ¬ (20 + d).Prime := by decide
  have := hdec (p - 20) (by omega); rwa [show 20 + (p - 20) = p by omega] at this
private lemma no_prime_90_96 : ∀ p : ℕ, 89 < p → p < 97 → ¬ p.Prime := by
  intro p h1 h2; have hdec : ∀ d < 7, ¬ (90 + d).Prime := by decide
  have := hdec (p - 90) (by omega); rwa [show 90 + (p - 90) = p by omega] at this
private lemma no_prime_24_28 : ∀ p : ℕ, 23 < p → p < 29 → ¬ p.Prime := by
  intro p h1 h2; have hdec : ∀ d < 5, ¬ (24 + d).Prime := by decide
  have := hdec (p - 24) (by omega); rwa [show 24 + (p - 24) = p by omega] at this
private lemma no_prime_84_88 : ∀ p : ℕ, 83 < p → p < 89 → ¬ p.Prime := by
  intro p h1 h2; have hdec : ∀ d < 5, ¬ (84 + d).Prime := by decide
  have := hdec (p - 84) (by omega); rwa [show 84 + (p - 84) = p by omega] at this

private lemma c15_cost_nonneg {p : ℕ} (hp : p.Prime) (e : ℕ) :
    0 ≤ phi 38550 p e - phi 38550 p (c15 p) := by
  apply phi_sub_nonneg hp.two_le
  · unfold c15
    split_ifs with h2 h3 h5 h7 h19 h89 h4567
    · subst h2; exact c15_up_2
    · subst h3; linarith [c15_up_3]
    · subst h5; linarith [c15_up_5]
    · subst h7; linarith [c15_up_7]
    · have hp11 : 11 ≤ p := by
        by_contra hlt; push Not at hlt
        have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
          have hdec : ∀ q < 11, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by decide
          exact hdec p hlt hp
        omega
      exact le_trans c15_up_11 (costUp_mono_prime (by decide) hp11 3)
    · have hp23 : 23 ≤ p := by
        by_contra hlt; push Not at hlt
        exact no_prime_20_22 p (by omega) hlt hp
      exact le_trans (by linarith [c15_up_23]) (costUp_mono_prime (by decide) hp23 2)
    · have hp97 : 97 ≤ p := by
        by_contra hlt; push Not at hlt
        exact no_prime_90_96 p (by omega) hlt hp
      exact le_trans (by linarith [c15_up_97]) (costUp_mono_prime (by decide) hp97 1)
    · have hp4583 : 4583 ≤ p := by
        by_contra hlt; push Not at hlt
        exact no_prime_4568_4582 p (by omega) hlt hp
      exact le_trans c15_up_4583 (costUp_mono_prime (by decide) hp4583 0)
  · unfold c15
    split_ifs with h2 h3 h5 h7 h19 h89 h4567
    · right; subst h2; linarith [c15_dn_2]
    · right; subst h3; linarith [c15_dn_3]
    · right; subst h5; linarith [c15_dn_5]
    · right; subst h7; linarith [c15_dn_7]
    · right; exact le_trans (by linarith [c15_dn_19]) (costDown_anti_prime hp.two_le h19 3)
    · right; exact le_trans (by linarith [c15_dn_89]) (costDown_anti_prime hp.two_le h89 2)
    · right; exact le_trans c15_dn_4567 (costDown_anti_prime hp.two_le h4567 1)
    · left; rfl

set_option maxHeartbeats 800000 in
private lemma two_pow_15_dvd_a15 : 2 ^ 15 ∣ a 15 := by
  have hne : {m : ℕ | 0 < m ∧ 15 * m ≤ sigma m}.Nonempty := ⟨K15, K15_valid⟩
  have hmem : 0 < a 15 ∧ 15 * a 15 ≤ sigma (a 15) := 𝓮            hne
  have ha_pos : 0 < a 15 := hmem.1
  have ha_sig : 15 * a 15 ≤ sigma (a 15) := hmem.2
  have ha_min : ∀ m : ℕ, 0 < m → 15 * m ≤ sigma m → a 15 ≤ m :=
    fun m hm1 hm2 => 𝓱           ⟨hm1, hm2⟩
  have ha_le : a 15 ≤ K15 := ha_min K15 K15_valid.1 K15_valid.2
  rw [(by decide : 𝒦         2).pow_dvd_iff_le_factorization ha_pos.ne']
  by_contra h2lt
  have h2le14 : (a 15).factorization 2 ≤ 14 := by omega
  set k := a 15
  set S := k.primeFactors ∪ (𝒩            4600).filter 𝒦        
  have hSp : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases 𝓉.mp                hp with h1 | h2
    · exact 𝒷                             h1
    · exact (𝒞.mp                 h2).2
  have hterm_nn : ∀ p ∈ S, 0 ≤ phi 38550 p (k.factorization p) - phi 38550 p (c15 p) :=
    fun p hp => c15_cost_nonneg (hSp p hp) _
  have hsum_lt : ∑ p ∈ S, (phi 38550 p (k.factorization p) - phi 38550 p (c15 p)) < 0.375 := by
    have hgap := lagrangian_gap_bound (M := 38550) (n := 15) (k := k) (k₀ := K15) (N := 4600)
      (c := c15) ha_pos (by decide) ha_le ha_sig (fun p hp => by unfold c15; split_ifs <;> omega)
    exact lt_of_le_of_lt hgap gap15_lt
  have hsingle : ∀ p ∈ S, phi 38550 p (k.factorization p) - phi 38550 p (c15 p) < 0.375 :=
    fun p hp => lt_of_le_of_lt (𝓘                    hterm_nn hp) hsum_lt
  have hpair : ∀ p q : ℕ, p ∈ S → q ∈ S → p ≠ q →
      (phi 38550 p (k.factorization p) - phi 38550 p (c15 p)) +
      (phi 38550 q (k.factorization q) - phi 38550 q (c15 q)) < 0.375 := by
    intro p q hp hq hpq
    have hsub : ({p, q} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [𝓂                , 𝓋                   ] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := 𝓌                                     hsub (fun x hx _ => hterm_nn x hx)
    rw [𝓣               hpq] at hle
    exact lt_of_le_of_lt hle hsum_lt
  have hmemS : ∀ p : ℕ, p < 4600 → p.Prime → p ∈ S := fun p hlt hp =>
    𝓗                      _ (𝒞.mpr                 ⟨𝒬.mpr                hlt, hp⟩)
  -- Establish exponent bounds for all primes <= 4567
  have h2eq : k.factorization 2 = 14 := by
    by_contra hne
    have hlt14 : k.factorization 2 + 1 ≤ 14 := by omega
    have h1 := phi_sub_ge_costDown (M := 38550) (p := 2) (c := 14) (e := k.factorization 2)
      (by decide) (by linarith [c15_dn_2]) hlt14
    have h2 := hsingle 2 (hmemS 2 (by decide) (by decide))
    simp only [c15, ↓reduceIte] at h2
    linarith [c15_dn_2]
  have h3_ub : k.factorization 3 ≤ 9 := by
    by_contra hgt; push Not at hgt
    have h1 := phi_sub_ge_costUp (M := 38550) (p := 3) (c := 9) (e := k.factorization 3)
      (by decide) (by linarith [c15_up_3]) hgt
    have h2 := hsingle 3 (hmemS 3 (by decide) (by decide))
    simp only [c15, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at h2
    linarith [c15_up_3]
  have h3_lb : 8 ≤ k.factorization 3 := by
    by_contra hlt; push Not at hlt
    have h1 := phi_sub_ge_costDown_two (M := 38550) (p := 3) (c := 9) (e := k.factorization 3)
      (by decide) (by linarith [c15_dn_3]) (by omega)
    have h2 := hsingle 3 (hmemS 3 (by decide) (by decide))
    simp only [c15, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at h2
    linarith [c15_dn_3, c15_dn_3_8]
  have h5_ub : k.factorization 5 ≤ 6 := by
    by_contra hgt; push Not at hgt
    have h1 := phi_sub_ge_costUp (M := 38550) (p := 5) (c := 6) (e := k.factorization 5)
      (by decide) (by linarith [c15_up_5]) hgt
    have h2 := hsingle 5 (hmemS 5 (by decide) (by decide))
    simp only [c15, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, ↓reduceIte] at h2
    linarith [c15_up_5]
  have h5_lb : 5 ≤ k.factorization 5 := by
    by_contra hlt; push Not at hlt
    have h1 := phi_sub_ge_costDown_two (M := 38550) (p := 5) (c := 6) (e := k.factorization 5)
      (by decide) (by linarith [c15_dn_5]) (by omega)
    have h2 := hsingle 5 (hmemS 5 (by decide) (by decide))
    simp only [c15, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, ↓reduceIte] at h2
    linarith [c15_dn_5, c15_dn_5_5]
  have h7_ub : k.factorization 7 ≤ 5 := by
    by_contra hgt; push Not at hgt
    have h1 := phi_sub_ge_costUp (M := 38550) (p := 7) (c := 5) (e := k.factorization 7)
      (by decide) (by linarith [c15_up_7]) hgt
    have h2 := hsingle 7 (hmemS 7 (by decide) (by decide))
    simp only [c15, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
      show (7 : ℕ) ≠ 5 by decide, ↓reduceIte] at h2
    linarith [c15_up_7]
  have h7_lb : 4 ≤ k.factorization 7 := by
    by_contra hlt; push Not at hlt
    have h1 := phi_sub_ge_costDown_two (M := 38550) (p := 7) (c := 5) (e := k.factorization 7)
      (by decide) (by linarith [c15_dn_7]) (by omega)
    have h2 := hsingle 7 (hmemS 7 (by decide) (by decide))
    simp only [c15, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
      show (7 : ℕ) ≠ 5 by decide, ↓reduceIte] at h2
    linarith [c15_dn_7, c15_dn_7_4]
  have h11_ub : k.factorization 11 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have h1 := phi_sub_ge_costUp_two (M := 38550) (p := 11) (c := 3) (e := k.factorization 11)
      (by decide) c15_up_11 (by omega)
    have h2 := hsingle 11 (hmemS 11 (by decide) (by decide))
    have hc11 : c15 11 = 3 := by decide
    rw [hc11] at h2
    linarith [c15_up_11, c15_up_11_4]
  have h23_ub : k.factorization 23 ≤ 3 := by
    by_contra hgt; push Not at hgt
    have h1 := phi_sub_ge_costUp_two (M := 38550) (p := 23) (c := 2) (e := k.factorization 23)
      (by decide) (by linarith [c15_up_23]) (by omega)
    have h2 := hsingle 23 (hmemS 23 (by decide) (by decide))
    have hc23 : c15 23 = 2 := by decide
    rw [hc23] at h2
    linarith [c15_up_23, c15_up_23_3]
  have h89_lb : 1 ≤ k.factorization 89 := by
    by_contra hlt; push Not at hlt
    have h1 := phi_sub_ge_costDown_two (M := 38550) (p := 89) (c := 2) (e := k.factorization 89)
      (by decide) (by linarith [c15_dn_89]) (by omega)
    have h2 := hsingle 89 (hmemS 89 (by decide) (by decide))
    have hc89 : c15 89 = 2 := by decide
    rw [hc89] at h2
    linarith [c15_dn_89, c15_dn_89_1]
  -- General upper bound for primes <= 4567 other than 11 and 23
  have hub_other : ∀ p : ℕ, p.Prime → p ≤ 4567 → p ≠ 11 → p ≠ 23 →
      k.factorization p ≤ c15 p := by
    intro p hp hp4567 hne11 hne23
    by_cases h2' : p = 2
    · subst h2'; have : c15 2 = 14 := (by decide); omega
    · by_contra hgt; push Not at hgt
      have h2 := hsingle p (hmemS p (by omega) hp)
      have hc_up_big : (0.375 : ℝ) ≤ costUp 38550 p (c15 p) := by
        unfold c15
        rw [if_neg h2']
        by_cases h3' : p = 3
        · subst h3'; rw [if_pos rfl]; exact c15_up_3
        · rw [if_neg h3']
          by_cases h5' : p = 5
          · subst h5'; rw [if_pos rfl]; exact c15_up_5
          · rw [if_neg h5']
            by_cases h7' : p = 7
            · subst h7'; rw [if_pos rfl]; exact c15_up_7
            · rw [if_neg h7']
              by_cases h19 : p ≤ 19
              · rw [if_pos h19]
                have hp13 : 13 ≤ p := by
                  by_contra hlt; push Not at hlt
                  have hdec : ∀ q < 13, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by decide
                  rcases hdec p hlt hp with rfl | rfl | rfl | rfl | rfl <;> omega
                exact le_trans c15_up_13 (costUp_mono_prime (by decide) hp13 3)
              · rw [if_neg h19]
                by_cases h89 : p ≤ 89
                · rw [if_pos h89]
                  have hp29 : 29 ≤ p := by
                    by_contra hlt; push Not at hlt
                    by_cases h23' : p < 23
                    · exact no_prime_20_22 p (by omega) h23' hp
                    · exact no_prime_24_28 p (by omega) hlt hp
                  exact le_trans c15_up_29 (costUp_mono_prime (by decide) hp29 2)
                · rw [if_neg h89, if_pos hp4567]
                  have hp97 : 97 ≤ p := by
                    by_contra hlt; push Not at hlt
                    exact no_prime_90_96 p (by omega) hlt hp
                  exact le_trans c15_up_97 (costUp_mono_prime (by decide) hp97 1)
      have h1 := phi_sub_ge_costUp (M := 38550) (p := p) (c := c15 p) (e := k.factorization p)
        hp.two_le (by linarith) hgt
      linarith
  -- General lower bound for primes <= 83 other than 3, 5, 7
  have hlb_small : ∀ p : ℕ, p.Prime → p ≤ 83 → p ≠ 3 → p ≠ 5 → p ≠ 7 →
      c15 p ≤ k.factorization p := by
    intro p hp hp83 hne3 hne5 hne7
    by_contra hlt; push Not at hlt
    have h2 := hsingle p (hmemS p (by omega) hp)
    have hc_dn_big : (0.375 : ℝ) ≤ costDown 38550 p (c15 p) := by
      unfold c15
      by_cases h2' : p = 2
      · subst h2'; rw [if_pos rfl]; exact c15_dn_2
      · rw [if_neg h2', if_neg hne3, if_neg hne5, if_neg hne7]
        by_cases h19 : p ≤ 19
        · rw [if_pos h19]
          exact le_trans c15_dn_19 (costDown_anti_prime hp.two_le h19 3)
        · rw [if_neg h19, if_pos (by omega : p ≤ 89)]
          exact le_trans c15_dn_83 (costDown_anti_prime hp.two_le hp83 2)
    have h1 := phi_sub_ge_costDown (M := 38550) (p := p) (c := c15 p) (e := k.factorization p)
      hp.two_le (by linarith) (by omega)
    linarith
  -- Now split into 3 cases on 4567 ∣ k and 4583 ∣ k
  have hp4567 : 𝒦         4567 := (isPrimeFast_iff (by decide)).mp (by decide)
  have hp4583 : 𝒦         4583 := (isPrimeFast_iff (by decide)).mp (by decide)
  by_cases hd4567 : 4567 ∣ k
  · by_cases hd4583 : 4583 ∣ k
    · -- Case 2: 4583 ∣ k => k * (3*5*7*89) >= CA15 * 4583 => k > K15
      have hfac_4583 : 1 ≤ k.factorization 4583 :=
        (hp4583.dvd_iff_one_le_factorization ha_pos.ne').mp hd4583
      have hdvd : CA15 * 4583 ∣ k * (3 * 5 * 7 * 89) := by
        rw [← 𝒱                           
            (𝒳               CA15_pos.ne' hp4583.ne_zero)
            (𝒳               ha_pos.ne' (by decide))]
        intro p
        rw [𝒪                     CA15_pos.ne' hp4583.ne_zero,
            𝒪                     ha_pos.ne' (by decide),
            Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
            CA15_factorization, hp4583.factorization, Finsupp.single_apply]
        by_cases hp : p.Prime
        · by_cases hp4583' : p = 4583
          · subst hp4583'
            have hc0 : c15 4583 = 0 := by decide
            simp only [hc0, ↓reduceIte, ite_self, zero_add]
            exact Nat.le_add_right_of_le hfac_4583
          · have hne' : (4583 : ℕ) ≠ p := fun h => hp4583' h.symm
            simp only [hne', ↓reduceIte, add_zero]
            by_cases hlt : p < 4600
            · rw [if_pos ⟨hlt, hp⟩]
              by_cases hp4567' : p ≤ 4567
              · by_cases hp89 : p ≤ 89
                · by_cases h3 : p = 3
                  · subst h3
                    have hc : c15 3 = 9 := by decide
                    have h3d : (3 * 5 * 7 * 89 : ℕ).factorization 3 = 1 := fac_9345_at (Or.inl rfl)
                    omega
                  · by_cases h5 : p = 5
                    · subst h5
                      have hc : c15 5 = 6 := by decide
                      have h5d : (3 * 5 * 7 * 89 : ℕ).factorization 5 = 1 := fac_9345_at (Or.inr (Or.inl rfl))
                      omega
                    · by_cases h7 : p = 7
                      · subst h7
                        have hc : c15 7 = 5 := by decide
                        have h7d : (3 * 5 * 7 * 89 : ℕ).factorization 7 = 1 := fac_9345_at (Or.inr (Or.inr (Or.inl rfl)))
                        omega
                      · by_cases h89' : p = 89
                        · subst h89'
                          have hc : c15 89 = 2 := by decide
                          have h89d : (3 * 5 * 7 * 89 : ℕ).factorization 89 = 1 := fac_9345_at (Or.inr (Or.inr (Or.inr rfl)))
                          omega
                        · have hp83 : p ≤ 83 := by
                            by_contra hgt; push Not at hgt
                            exact no_prime_84_88 p hgt (by omega) hp
                          have := hlb_small p hp hp83 h3 h5 h7
                          omega
                · -- 97 <= p <= 4567: c15 p = 1 <= k.factorization 4583 <= k.factorization p
                  have hc1 : c15 p = 1 := by unfold c15; split_ifs <;> omega
                  have hmono := factorization_anti_of_minimal ha_pos ha_sig ha_min hp hp4583 (by omega)
                  omega
              · have hc0 : c15 p = 0 := by unfold c15; split_ifs <;> omega
                omega
            · rw [if_neg (fun h => hlt h.1)]; omega
        · rw [if_neg (fun h => hp h.2), if_neg (fun h => hp (by subst h; exact hp4583))]; omega
      have hle := 𝒸             (𝒹           ha_pos (by decide)) hdvd
      exact lt_contradiction_of_mul ha_le hle K15_mul_21 K15_pos (by decide)
    · -- Case 3: 4567 ∣ k and ¬ (4583 ∣ k)
      have hfac_4567 : 1 ≤ k.factorization 4567 :=
        (hp4567.dvd_iff_one_le_factorization ha_pos.ne').mp hd4567
      have hfac_4583 : k.factorization 4583 = 0 := 𝒿                                    hd4583
      have hfac_gt_4567 : ∀ p : ℕ, p.Prime → 4567 < p → k.factorization p = 0 := by
        intro p hp hgt
        have hp4583_le : 4583 ≤ p := by
          by_contra hlt; push Not at hlt
          exact no_prime_4568_4582 p hgt hlt hp
        rcases eq_or_lt_of_le hp4583_le with rfl | hlt
        · exact hfac_4583
        · have hmono := factorization_anti_of_minimal ha_pos ha_sig ha_min hp4583 hp hlt
          omega
      have hfac_mid : ∀ p : ℕ, p.Prime → 89 < p → p ≤ 4567 → k.factorization p = 1 := by
        intro p hp hgt hle
        have hub := hub_other p hp hle (by omega) (by omega)
        have hc1 : c15 p = 1 := by unfold c15; split_ifs <;> omega
        have hlb : 1 ≤ k.factorization p := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hfac_4567
          · exact le_trans hfac_4567 (factorization_anti_of_minimal ha_pos ha_sig ha_min hp hp4567 hlt)
        omega
      -- Helper: if k.factorization 5 = 5, contradiction since no other down-move is affordable
      have h5_eq6 : k.factorization 5 = 6 := by
        by_contra h5ne
        have h5eq5 : k.factorization 5 = 5 := by omega
        have hc5 : (0.363 : ℝ) ≤ phi 38550 5 (k.factorization 5) - phi 38550 5 (c15 5) := by
          have hc : c15 5 = 6 := by decide
          rw [hc]
          exact le_trans c15_dn_5 (phi_sub_ge_costDown (by decide) (by linarith [c15_dn_5]) (by omega))
        have h3eq9 : k.factorization 3 = 9 := by
          by_contra h3ne
          have hc3 : (0.206 : ℝ) ≤ phi 38550 3 (k.factorization 3) - phi 38550 3 (c15 3) := by
            have hc : c15 3 = 9 := by decide
            rw [hc]
            exact le_trans c15_dn_3 (phi_sub_ge_costDown (by decide) (by linarith [c15_dn_3]) (by omega))
          have hp35 := hpair 5 3 (hmemS 5 (by decide) (by decide)) (hmemS 3 (by decide) (by decide)) (by decide)
          linarith
        have h7eq5 : k.factorization 7 = 5 := by
          by_contra h7ne
          have hc7 : (0.019 : ℝ) ≤ phi 38550 7 (k.factorization 7) - phi 38550 7 (c15 7) := by
            have hc : c15 7 = 5 := by decide
            rw [hc]
            exact le_trans c15_dn_7 (phi_sub_ge_costDown (by decide) (by linarith [c15_dn_7]) (by omega))
          have hp57 := hpair 5 7 (hmemS 5 (by decide) (by decide)) (hmemS 7 (by decide) (by decide)) (by decide)
          linarith
        have h89eq2 : k.factorization 89 = 2 := by
          by_contra h89ne
          have h89le : k.factorization 89 ≤ 2 := by
            have := hub_other 89 (by decide) (by decide) (by decide) (by decide)
            have hc : c15 89 = 2 := by decide
            omega
          have hc89 : (0.322 : ℝ) ≤ phi 38550 89 (k.factorization 89) - phi 38550 89 (c15 89) := by
            have hc : c15 89 = 2 := by decide
            rw [hc]
            exact le_trans c15_dn_89 (phi_sub_ge_costDown (by decide) (by linarith [c15_dn_89]) (by omega))
          have hp589 := hpair 5 89 (hmemS 5 (by decide) (by decide)) (hmemS 89 (by decide) (by decide)) (by decide)
          linarith
        -- Now CA15 ∣ k * 5, contradicting k ≤ K15 since K15 * 21 = CA15 * 2!
        have hdvd5 : CA15 ∣ k * 5 := by
          rw [← 𝒱                            CA15_pos.ne' (𝒳               ha_pos.ne' (by decide))]
          intro p
          rw [𝒪                     ha_pos.ne' (by decide), Finsupp.coe_add, Pi.add_apply,
              CA15_factorization, (by decide : 𝒦         5).factorization, Finsupp.single_apply]
          by_cases hp : p < 4600 ∧ p.Prime
          · rw [if_pos hp]
            by_cases hle4567 : p ≤ 4567
            · by_cases hle89 : p ≤ 89
              · by_cases h3 : p = 3
                · subst h3; have : c15 3 = 9 := (by decide); omega
                · by_cases h5 : p = 5
                  · subst h5; have : c15 5 = 6 := (by decide); simp; omega
                  · by_cases h7 : p = 7
                    · subst h7; have : c15 7 = 5 := (by decide); omega
                    · by_cases h89' : p = 89
                      · subst h89'; have : c15 89 = 2 := (by decide); omega
                      · have hp83 : p ≤ 83 := by
                          by_contra hgt; push Not at hgt
                          exact no_prime_84_88 p hgt (by omega) hp.2
                        have := hlb_small p hp.2 hp83 h3 h5 h7
                        omega
              · have hc1 : c15 p = 1 := by unfold c15; split_ifs <;> omega
                have := hfac_mid p hp.2 (by omega) hle4567
                omega
            · have hc0 : c15 p = 0 := by unfold c15; split_ifs <;> omega
              omega
          · rw [if_neg hp]; omega
        have hle5 := 𝒸             (𝒹           ha_pos (by decide)) hdvd5
        exact lt_contradiction_of_mul1 ha_le hle5 K15_mul_21 K15_pos (by decide)
      -- Helper for abundancy upper bound when k.primeFactors ⊆ (range 4600).filter Prime
      have hk_pf : k.primeFactors ⊆ (𝒩            4600).filter 𝒦         := by
        intro p hp
        have h1 := 𝓅.mp                    hp
        have hpos : 0 < k.factorization p := (h1.1.dvd_iff_one_le_factorization h1.2.2).mp h1.2.1
        have hle : p ≤ 4567 := by
          by_contra hgt; push Not at hgt
          have := hfac_gt_4567 p h1.1 hgt; omega
        exact 𝒞.mpr                 ⟨𝒬.mpr                (by omega), h1.1⟩
      -- Subcase 3a: k.factorization 89 = 1 vs Subcase 3b: k.factorization 89 = 2
      have h89_ub : k.factorization 89 ≤ 2 := by
        have := hub_other 89 (by decide) (by decide) (by decide) (by decide)
        have hc : c15 89 = 2 := by decide
        omega
      by_cases h89eq1 : k.factorization 89 = 1
      · -- Subcase 3a: v_89 = 1 => v_3 = 9 and v_23 = 2
        have hc89 : (0.322 : ℝ) ≤ phi 38550 89 (k.factorization 89) - phi 38550 89 (c15 89) := by
          have hc : c15 89 = 2 := by decide
          rw [hc]
          exact le_trans c15_dn_89 (phi_sub_ge_costDown (by decide) (by linarith [c15_dn_89]) (by omega))
        have h3eq9 : k.factorization 3 = 9 := by
          by_contra h3ne
          have hc3 : (0.206 : ℝ) ≤ phi 38550 3 (k.factorization 3) - phi 38550 3 (c15 3) := by
            have hc : c15 3 = 9 := by decide
            rw [hc]
            exact le_trans c15_dn_3 (phi_sub_ge_costDown (by decide) (by linarith [c15_dn_3]) (by omega))
          have hp := hpair 89 3 (hmemS 89 (by decide) (by decide)) (hmemS 3 (by decide) (by decide)) (by decide)
          linarith
        have h23eq2 : k.factorization 23 ≤ 2 := by
          by_contra h23gt; push Not at h23gt
          have hc23 : (0.103 : ℝ) ≤ phi 38550 23 (k.factorization 23) - phi 38550 23 (c15 23) := by
            have hc : c15 23 = 2 := by decide
            rw [hc]
            exact le_trans c15_up_23 (phi_sub_ge_costUp (by decide) (by linarith [c15_up_23]) (by omega))
          have hp := hpair 89 23 (hmemS 89 (by decide) (by decide)) (hmemS 23 (by decide) (by decide)) (by decide)
          linarith
        -- Split on v_11 <= 3 vs v_11 = 4
        by_cases h11le3 : k.factorization 11 ≤ 3
        · -- Then k.factorization p <= c15 p for all p, and at 89 it is 1 < 2
          have hab_le : abundancy k * stepRatio 89 1 ≤ abundancy CA15 := by
            set P := (𝒩            4600).filter 𝒦        
            have h89P : 89 ∈ P := 𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩
            rw [abundancy_eq_prod ha_pos P hk_pf (fun p hp => (𝒞.mp                 hp).2),
                CA15_abundancy,
                ← 𝒯                     P (fun p => primeAbund p (k.factorization p)) h89P,
                ← 𝒯                     P (fun p => primeAbund p (c15 p)) h89P]
            have h89_eq : primeAbund 89 (k.factorization 89) * stepRatio 89 1 = primeAbund 89 (c15 89) := by
              rw [h89eq1, show c15 89 = 2 by decide, ← primeAbund_succ (by decide)]
            have hrest : ∏ p ∈ P.erase 89, primeAbund p (k.factorization p) ≤
                ∏ p ∈ P.erase 89, primeAbund p (c15 p) := by
              refine 𝒵                  
                (fun p hp => (primeAbund_pos (𝒞.mp                 (𝒢                       hp)).2.two_le _).le)
                (fun p hp => ?_)
              have hpf := 𝒞.mp                 (𝒢                       hp)
              refine primeAbund_mono hpf.2.two_le ?_
              by_cases hle4567 : p ≤ 4567
              · by_cases h11 : p = 11
                · subst h11; have : c15 11 = 3 := (by decide); omega
                · by_cases h23 : p = 23
                  · subst h23; have : c15 23 = 2 := (by decide); omega
                  · exact hub_other p hpf.2 hle4567 h11 h23
              · rw [hfac_gt_4567 p hpf.2 (by omega)]; exact 𝓁           _
            calc (primeAbund 89 (k.factorization 89) *
                    ∏ p ∈ P.erase 89, primeAbund p (k.factorization p)) * stepRatio 89 1
                = (primeAbund 89 (k.factorization 89) * stepRatio 89 1) *
                    ∏ p ∈ P.erase 89, primeAbund p (k.factorization p) := by ring
              _ = primeAbund 89 (c15 89) * ∏ p ∈ P.erase 89, primeAbund p (k.factorization p) := by
                  rw [h89_eq]
              _ ≤ primeAbund 89 (c15 89) * ∏ p ∈ P.erase 89, primeAbund p (c15 p) :=
                  mul_le_mul_of_nonneg_left hrest (primeAbund_pos (by decide) _).le
          have hab_ge : (15 : ℝ) ≤ abundancy k := abundancy_ge_of_mul_le ha_pos ha_sig
          have hsr89 : stepRatio 89 1 = ((89 : ℝ) ^ 3 - 1) / (89 * ((89 : ℝ) ^ 2 - 1)) := by
            unfold stepRatio; norm_num
          have hle15 := le_trans (mul_le_mul_of_nonneg_right hab_ge (stepRatio_pos (by decide) 1).le)
            (le_trans hab_le CA15_abundancy_le)
          rw [hsr89] at hle15
          unfold scale at hle15
          norm_num at hle15
        · -- v_11 = 4: first show v_7 = 4 (else k * 89 >= CA15 * 11 => k > K15)
          have h11eq4 : k.factorization 11 = 4 := by omega
          have h7eq4 : k.factorization 7 = 4 := by
            by_contra h7ne
            have h7eq5 : k.factorization 7 = 5 := by omega
            have hdvd : CA15 * 11 ∣ k * 89 := by
              rw [← 𝒱                            (𝒳               CA15_pos.ne' (by decide))
                  (𝒳               ha_pos.ne' (by decide))]
              intro p
              rw [𝒪                     CA15_pos.ne' (by decide),
                  𝒪                     ha_pos.ne' (by decide),
                  Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
                  CA15_factorization,
                  (by decide : 𝒦         11).factorization, (by decide : 𝒦         89).factorization,
                  Finsupp.single_apply, Finsupp.single_apply]
              by_cases hp : p < 4600 ∧ p.Prime
              · rw [if_pos hp]
                by_cases hle4567 : p ≤ 4567
                · by_cases hle89 : p ≤ 89
                  · by_cases h3 : p = 3
                    · subst h3; have : c15 3 = 9 := (by decide); simp; omega
                    · by_cases h5 : p = 5
                      · subst h5; have : c15 5 = 6 := (by decide); simp; omega
                      · by_cases h7 : p = 7
                        · subst h7; have : c15 7 = 5 := (by decide); simp; omega
                        · by_cases h11 : p = 11
                          · subst h11; have : c15 11 = 3 := (by decide); simp; omega
                          · by_cases h89' : p = 89
                            · subst h89'; have : c15 89 = 2 := (by decide); simp; omega
                            · have hp83 : p ≤ 83 := by
                                by_contra hgt; push Not at hgt
                                exact no_prime_84_88 p hgt (by omega) hp.2
                              have := hlb_small p hp.2 hp83 h3 h5 h7
                              have hne11 : (11 : ℕ) ≠ p := fun h => h11 h.symm
                              simp [hne11]; omega
                  · have hc1 : c15 p = 1 := by unfold c15; split_ifs <;> omega
                    have := hfac_mid p hp.2 (by omega) hle4567
                    have hne11 : (11 : ℕ) ≠ p := by omega
                    simp [hne11]; omega
                · have hc0 : c15 p = 0 := by unfold c15; split_ifs <;> omega
                  have hne11 : (11 : ℕ) ≠ p := by omega
                  simp [hne11, hc0]
              · rw [if_neg hp]
                have hne11 : (11 : ℕ) ≠ p := fun h => hp ⟨by omega, by subst h; decide⟩
                simp [hne11]
            have hle := 𝒸             (𝒹           ha_pos (by decide)) hdvd
            exact lt_contradiction_of_mul ha_le hle K15_mul_21 K15_pos (by decide)
          -- Now v_7 = 4, v_89 = 1, v_11 = 4, all others <= c15: abundancy < 15!
          have hab_le : abundancy k * (stepRatio 7 4 * stepRatio 89 1) ≤
              abundancy CA15 * stepRatio 11 3 := by
            set P := (𝒩            4600).filter 𝒦        
            have h7P : 7 ∈ P := 𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩
            have h11P : 11 ∈ P.erase 7 := 𝒥.mpr                ⟨by decide,
              𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩
            have h89P : 89 ∈ (P.erase 7).erase 11 := 𝒥.mpr                ⟨by decide,
              𝒥.mpr                ⟨by decide,
                𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩⟩
            set P' := ((P.erase 7).erase 11).erase 89
            have hsplit : ∀ f : ℕ → ℝ,
                (∏ p ∈ P, f p) = f 7 * (f 11 * (f 89 * ∏ p ∈ P', f p)) := by
              intro f
              rw [← 𝒯                     P f h7P, ← 𝒯                     (P.erase 7) f h11P,
                  ← 𝒯                     ((P.erase 7).erase 11) f h89P]
            rw [abundancy_eq_prod ha_pos P hk_pf (fun p hp => (𝒞.mp                 hp).2),
                CA15_abundancy, hsplit, hsplit]
            have hrest : ∏ p ∈ P', primeAbund p (k.factorization p) ≤
                ∏ p ∈ P', primeAbund p (c15 p) := by
              refine 𝒵                  
                (fun p hp => (primeAbund_pos (𝒞.mp                
                  (𝒢                       (𝒢                       (𝒢                       hp)))).2.two_le _).le)
                (fun p hp => ?_)
              have hne89 : p ≠ 89 := (𝒥.mp                hp).1
              have hp2 := (𝒥.mp                hp).2
              have hne11 : p ≠ 11 := (𝒥.mp                hp2).1
              have hp3 := (𝒥.mp                hp2).2
              have hpf := 𝒞.mp                 (𝒢                       hp3)
              refine primeAbund_mono hpf.2.two_le ?_
              by_cases hle4567 : p ≤ 4567
              · by_cases h23 : p = 23
                · subst h23; have : c15 23 = 2 := (by decide); omega
                · exact hub_other p hpf.2 hle4567 hne11 h23
              · rw [hfac_gt_4567 p hpf.2 (by omega)]; exact 𝓁           _
            have h7_eq : primeAbund 7 (k.factorization 7) * stepRatio 7 4 = primeAbund 7 (c15 7) := by
              rw [h7eq4, show c15 7 = 5 by decide, ← primeAbund_succ (by decide)]
            have h89_eq : primeAbund 89 (k.factorization 89) * stepRatio 89 1 = primeAbund 89 (c15 89) := by
              rw [h89eq1, show c15 89 = 2 by decide, ← primeAbund_succ (by decide)]
            have h11_eq : primeAbund 11 (k.factorization 11) = primeAbund 11 (c15 11) * stepRatio 11 3 := by
              rw [h11eq4, show c15 11 = 3 by decide, ← primeAbund_succ (by decide)]
            have hfac_pos : 0 ≤ primeAbund 7 (c15 7) * (primeAbund 11 (c15 11) *
                (primeAbund 89 (c15 89) * stepRatio 11 3)) :=
              (mul_pos (primeAbund_pos (by decide) _)
                (mul_pos (primeAbund_pos (by decide) _)
                  (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) 3)))).le
            calc primeAbund 7 (k.factorization 7) * (primeAbund 11 (k.factorization 11) *
                  (primeAbund 89 (k.factorization 89) * ∏ p ∈ P', primeAbund p (k.factorization p))) *
                  (stepRatio 7 4 * stepRatio 89 1)
                = (primeAbund 7 (k.factorization 7) * stepRatio 7 4) *
                  (primeAbund 11 (k.factorization 11) *
                  ((primeAbund 89 (k.factorization 89) * stepRatio 89 1) *
                    ∏ p ∈ P', primeAbund p (k.factorization p))) := by ring
              _ = primeAbund 7 (c15 7) * (primeAbund 11 (c15 11) *
                  (primeAbund 89 (c15 89) * stepRatio 11 3)) *
                  ∏ p ∈ P', primeAbund p (k.factorization p) := by
                  rw [h7_eq, h89_eq, h11_eq]; ring
              _ ≤ primeAbund 7 (c15 7) * (primeAbund 11 (c15 11) *
                  (primeAbund 89 (c15 89) * stepRatio 11 3)) *
                  ∏ p ∈ P', primeAbund p (c15 p) :=
                  mul_le_mul_of_nonneg_left hrest hfac_pos
              _ = primeAbund 7 (c15 7) * (primeAbund 11 (c15 11) *
                  (primeAbund 89 (c15 89) * ∏ p ∈ P', primeAbund p (c15 p))) *
                  stepRatio 11 3 := by ring
          have hab_ge : (15 : ℝ) ≤ abundancy k := abundancy_ge_of_mul_le ha_pos ha_sig
          have hpos_sr : 0 < stepRatio 7 4 * stepRatio 89 1 :=
            mul_pos (stepRatio_pos (by decide) 4) (stepRatio_pos (by decide) 1)
          have hle15 := le_trans (mul_le_mul_of_nonneg_right hab_ge hpos_sr.le)
            (le_trans hab_le (mul_le_mul_of_nonneg_right CA15_abundancy_le (stepRatio_pos (by decide) 3).le))
          have hsr7 : stepRatio 7 4 = ((7 : ℝ) ^ 6 - 1) / (7 * ((7 : ℝ) ^ 5 - 1)) := by
            unfold stepRatio; norm_num
          have hsr89 : stepRatio 89 1 = ((89 : ℝ) ^ 3 - 1) / (89 * ((89 : ℝ) ^ 2 - 1)) := by
            unfold stepRatio; norm_num
          have hsr11 : stepRatio 11 3 = ((11 : ℝ) ^ 5 - 1) / (11 * ((11 : ℝ) ^ 4 - 1)) := by
            unfold stepRatio; norm_num
          rw [hsr7, hsr89, hsr11] at hle15
          unfold scale at hle15
          norm_num at hle15
      · -- Subcase 3b: v_89 = 2
        have h89eq2 : k.factorization 89 = 2 := by omega
        -- Every prime except {3, 7} satisfies k.factorization p >= c15 p!
        have hlb_all : ∀ p : ℕ, p.Prime → p ≤ 4567 → p ≠ 3 → p ≠ 7 →
            c15 p ≤ k.factorization p := by
          intro p hp hp4567 hne3 hne7
          by_cases hle89 : p ≤ 89
          · by_cases h5 : p = 5
            · subst h5; have : c15 5 = 6 := (by decide); omega
            · by_cases h89' : p = 89
              · subst h89'; have : c15 89 = 2 := (by decide); omega
              · have hp83 : p ≤ 83 := by
                  by_contra hgt; push Not at hgt
                  exact no_prime_84_88 p hgt (by omega) hp
                exact hlb_small p hp hp83 hne3 h5 hne7
          · have hc1 : c15 p = 1 := by unfold c15; split_ifs <;> omega
            have := hfac_mid p hp (by omega) hp4567
            omega
        -- If v_11 >= 4, then CA15 * 11 ∣ k * 21 => contradiction with k ≤ K15
        have h11le3 : k.factorization 11 ≤ 3 := by
          by_contra hgt; push Not at hgt
          have hdvd : CA15 * 11 ∣ k * 21 := by
            rw [← 𝒱                            (𝒳               CA15_pos.ne' (by decide))
                (𝒳               ha_pos.ne' (by decide))]
            intro p
            rw [𝒪                     CA15_pos.ne' (by decide),
                𝒪                     ha_pos.ne' (by decide),
                Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
                CA15_factorization, (by decide : 𝒦         11).factorization,
                Finsupp.single_apply]
            have h21f : (21 : ℕ) = 3 * 7 := by norm_num
            rw [h21f, 𝒪                     (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
                (by decide : 𝒦         3).factorization, (by decide : 𝒦         7).factorization,
                Finsupp.single_apply, Finsupp.single_apply]
            by_cases hp : p < 4600 ∧ p.Prime
            · rw [if_pos hp]
              by_cases hle4567 : p ≤ 4567
              · by_cases h3 : p = 3
                · subst h3; have : c15 3 = 9 := (by decide); simp; omega
                · by_cases h7 : p = 7
                  · subst h7; have : c15 7 = 5 := (by decide); simp; omega
                  · by_cases h11 : p = 11
                    · subst h11; have : c15 11 = 3 := (by decide); simp; omega
                    · have := hlb_all p hp.2 hle4567 h3 h7
                      have hne11 : (11 : ℕ) ≠ p := fun h => h11 h.symm
                      simp [hne11]; omega
              · have hc0 : c15 p = 0 := by unfold c15; split_ifs <;> omega
                have hne11 : (11 : ℕ) ≠ p := by omega
                simp [hne11, hc0]
            · rw [if_neg hp]
              have hne11 : (11 : ℕ) ≠ p := fun h => hp ⟨by omega, by subst h; decide⟩
              simp [hne11]
          have hle := 𝒸             (𝒹           ha_pos (by decide)) hdvd
          exact lt_contradiction_of_mul ha_le hle K15_mul_21 K15_pos (by decide)
        -- If v_23 >= 3, then CA15 * 23 ∣ k * 21 => contradiction with k ≤ K15
        have h23le2 : k.factorization 23 ≤ 2 := by
          by_contra hgt; push Not at hgt
          have hdvd : CA15 * 23 ∣ k * 21 := by
            rw [← 𝒱                            (𝒳               CA15_pos.ne' (by decide))
                (𝒳               ha_pos.ne' (by decide))]
            intro p
            rw [𝒪                     CA15_pos.ne' (by decide),
                𝒪                     ha_pos.ne' (by decide),
                Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
                CA15_factorization, (by decide : 𝒦         23).factorization,
                Finsupp.single_apply]
            have h21f : (21 : ℕ) = 3 * 7 := by norm_num
            rw [h21f, 𝒪                     (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
                (by decide : 𝒦         3).factorization, (by decide : 𝒦         7).factorization,
                Finsupp.single_apply, Finsupp.single_apply]
            by_cases hp : p < 4600 ∧ p.Prime
            · rw [if_pos hp]
              by_cases hle4567 : p ≤ 4567
              · by_cases h3 : p = 3
                · subst h3; have : c15 3 = 9 := (by decide); simp; omega
                · by_cases h7 : p = 7
                  · subst h7; have : c15 7 = 5 := (by decide); simp; omega
                  · by_cases h23 : p = 23
                    · subst h23; have : c15 23 = 2 := (by decide); simp; omega
                    · have := hlb_all p hp.2 hle4567 h3 h7
                      have hne23 : (23 : ℕ) ≠ p := fun h => h23 h.symm
                      simp [hne23]; omega
              · have hc0 : c15 p = 0 := by unfold c15; split_ifs <;> omega
                have hne23 : (23 : ℕ) ≠ p := by omega
                simp [hne23, hc0]
            · rw [if_neg hp]
              have hne23 : (23 : ℕ) ≠ p := fun h => hp ⟨by omega, by subst h; decide⟩
              simp [hne23]
          have hle := 𝒸             (𝒹           ha_pos (by decide)) hdvd
          exact lt_contradiction_of_mul ha_le hle K15_mul_21 K15_pos (by decide)
        -- Must have v_3 = 8 (else CA15 ∣ k * 7 => k * 14 >= K15 * 21)
        have h3eq8 : k.factorization 3 = 8 := by
          by_contra h3ne
          have h3eq9 : k.factorization 3 = 9 := by omega
          have hdvd : CA15 ∣ k * 7 := by
            rw [← 𝒱                            CA15_pos.ne'
                (𝒳               ha_pos.ne' (by decide))]
            intro p
            rw [𝒪                     ha_pos.ne' (by decide), Finsupp.coe_add, Pi.add_apply,
                CA15_factorization, (by decide : 𝒦         7).factorization,
                Finsupp.single_apply]
            by_cases hp : p < 4600 ∧ p.Prime
            · rw [if_pos hp]
              by_cases hle4567 : p ≤ 4567
              · by_cases h3 : p = 3
                · subst h3; have : c15 3 = 9 := (by decide); omega
                · by_cases h7 : p = 7
                  · subst h7; have : c15 7 = 5 := (by decide); simp; omega
                  · have := hlb_all p hp.2 hle4567 h3 h7; omega
              · have hc0 : c15 p = 0 := by unfold c15; split_ifs <;> omega
                omega
            · rw [if_neg hp]; omega
          have hle := 𝒸             (𝒹           ha_pos (by decide)) hdvd
          exact lt_contradiction_of_mul1 ha_le hle K15_mul_21 K15_pos (by decide)
        -- Must have v_7 = 4 (else CA15 ∣ k * 3 => k * 6 >= K15 * 21)
        have h7eq4 : k.factorization 7 = 4 := by
          by_contra h7ne
          have h7eq5 : k.factorization 7 = 5 := by omega
          have hdvd : CA15 ∣ k * 3 := by
            rw [← 𝒱                            CA15_pos.ne'
                (𝒳               ha_pos.ne' (by decide))]
            intro p
            rw [𝒪                     ha_pos.ne' (by decide), Finsupp.coe_add, Pi.add_apply,
                CA15_factorization, (by decide : 𝒦         3).factorization,
                Finsupp.single_apply]
            by_cases hp : p < 4600 ∧ p.Prime
            · rw [if_pos hp]
              by_cases hle4567 : p ≤ 4567
              · by_cases h3 : p = 3
                · subst h3; have : c15 3 = 9 := (by decide); simp; omega
                · by_cases h7 : p = 7
                  · subst h7; have : c15 7 = 5 := (by decide); omega
                  · have := hlb_all p hp.2 hle4567 h3 h7; omega
              · have hc0 : c15 p = 0 := by unfold c15; split_ifs <;> omega
                omega
            · rw [if_neg hp]; omega
          have hle := 𝒸             (𝒹           ha_pos (by decide)) hdvd
          exact lt_contradiction_of_mul1 ha_le hle K15_mul_21 K15_pos (by decide)
        -- Now v_3 = 8, v_7 = 4, and all other primes <= c15: abundancy < 15!
        have hab_le : abundancy k * (stepRatio 3 8 * stepRatio 7 4) ≤ abundancy CA15 := by
          set P := (𝒩            4600).filter 𝒦        
          have h3P : 3 ∈ P := 𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩
          have h7P : 7 ∈ P.erase 3 := 𝒥.mpr                ⟨by decide,
            𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩
          set P' := (P.erase 3).erase 7
          have hsplit : ∀ f : ℕ → ℝ, (∏ p ∈ P, f p) = f 3 * (f 7 * ∏ p ∈ P', f p) := by
            intro f
            rw [← 𝒯                     P f h3P, ← 𝒯                     (P.erase 3) f h7P]
          rw [abundancy_eq_prod ha_pos P hk_pf (fun p hp => (𝒞.mp                 hp).2),
              CA15_abundancy, hsplit, hsplit]
          have hrest : ∏ p ∈ P', primeAbund p (k.factorization p) ≤
              ∏ p ∈ P', primeAbund p (c15 p) := by
            refine 𝒵                  
              (fun p hp => (primeAbund_pos (𝒞.mp                
                (𝒢                       (𝒢                       hp))).2.two_le _).le)
              (fun p hp => ?_)
            have hpf := 𝒞.mp                
              (𝒢                       (𝒢                       hp))
            refine primeAbund_mono hpf.2.two_le ?_
            by_cases hle4567 : p ≤ 4567
            · by_cases h11 : p = 11
              · subst h11; have : c15 11 = 3 := (by decide); omega
              · by_cases h23 : p = 23
                · subst h23; have : c15 23 = 2 := (by decide); omega
                · exact hub_other p hpf.2 hle4567 h11 h23
            · rw [hfac_gt_4567 p hpf.2 (by omega)]; exact 𝓁           _
          have h3_eq : primeAbund 3 (k.factorization 3) * stepRatio 3 8 = primeAbund 3 (c15 3) := by
            rw [h3eq8, show c15 3 = 9 by decide, ← primeAbund_succ (by decide)]
          have h7_eq : primeAbund 7 (k.factorization 7) * stepRatio 7 4 = primeAbund 7 (c15 7) := by
            rw [h7eq4, show c15 7 = 5 by decide, ← primeAbund_succ (by decide)]
          calc primeAbund 3 (k.factorization 3) * (primeAbund 7 (k.factorization 7) *
                ∏ p ∈ P', primeAbund p (k.factorization p)) * (stepRatio 3 8 * stepRatio 7 4)
              = (primeAbund 3 (k.factorization 3) * stepRatio 3 8) *
                ((primeAbund 7 (k.factorization 7) * stepRatio 7 4) *
                  ∏ p ∈ P', primeAbund p (k.factorization p)) := by ring
            _ = (primeAbund 3 (c15 3) * primeAbund 7 (c15 7)) *
                ∏ p ∈ P', primeAbund p (k.factorization p) := by rw [h3_eq, h7_eq]; ring
            _ ≤ (primeAbund 3 (c15 3) * primeAbund 7 (c15 7)) *
                ∏ p ∈ P', primeAbund p (c15 p) :=
                mul_le_mul_of_nonneg_left hrest
                  (mul_pos (primeAbund_pos (by decide) _) (primeAbund_pos (by decide) _)).le
            _ = primeAbund 3 (c15 3) * (primeAbund 7 (c15 7) *
                ∏ p ∈ P', primeAbund p (c15 p)) := by ring
        have hab_ge : (15 : ℝ) ≤ abundancy k := abundancy_ge_of_mul_le ha_pos ha_sig
        have hpos_sr : 0 < stepRatio 3 8 * stepRatio 7 4 :=
          mul_pos (stepRatio_pos (by decide) 8) (stepRatio_pos (by decide) 4)
        have hle15 := le_trans (mul_le_mul_of_nonneg_right hab_ge hpos_sr.le)
          (le_trans hab_le CA15_abundancy_le)
        have hsr3 : stepRatio 3 8 = ((3 : ℝ) ^ 10 - 1) / (3 * ((3 : ℝ) ^ 9 - 1)) := by
          unfold stepRatio; norm_num
        have hsr7 : stepRatio 7 4 = ((7 : ℝ) ^ 6 - 1) / (7 * ((7 : ℝ) ^ 5 - 1)) := by
          unfold stepRatio; norm_num
        rw [hsr3, hsr7] at hle15
        unfold scale at hle15
        norm_num at hle15
  · -- Case 1: ¬ (4567 ∣ k) => v_q(k) = 0 for all q >= 4567, abundancy < 15!
    have hfac_4567 : k.factorization 4567 = 0 := 𝒿                                    hd4567
    have hfac_ge_4567 : ∀ p : ℕ, p.Prime → 4567 ≤ p → k.factorization p = 0 := by
      intro p hp hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact hfac_4567
      · have hmono := factorization_anti_of_minimal ha_pos ha_sig ha_min hp4567 hp hlt
        omega
    have hk_pf : k.primeFactors ⊆ (𝒩            4600).filter 𝒦         := by
      intro p hp
      have h1 := 𝓅.mp                    hp
      have hpos : 0 < k.factorization p := (h1.1.dvd_iff_one_le_factorization h1.2.2).mp h1.2.1
      have hlt : p < 4567 := by
        by_contra hge; push Not at hge
        have := hfac_ge_4567 p h1.1 hge; omega
      exact 𝒞.mpr                 ⟨𝒬.mpr                (by omega), h1.1⟩
    have hab_le : abundancy k * stepRatio 4567 0 ≤
        abundancy CA15 * (stepRatio 11 3 * stepRatio 23 2) := by
      set P := (𝒩            4600).filter 𝒦        
      have h4567P : 4567 ∈ P := 𝒞.mpr                 ⟨𝒬.mpr                (by decide), hp4567⟩
      have h11P : 11 ∈ P.erase 4567 := 𝒥.mpr                ⟨by decide,
        𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩
      have h23P : 23 ∈ (P.erase 4567).erase 11 := 𝒥.mpr                ⟨by decide,
        𝒥.mpr                ⟨by decide,
          𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩⟩
      set P' := ((P.erase 4567).erase 11).erase 23
      have hsplit : ∀ f : ℕ → ℝ,
          (∏ p ∈ P, f p) = f 4567 * (f 11 * (f 23 * ∏ p ∈ P', f p)) := by
        intro f
        rw [← 𝒯                     P f h4567P, ← 𝒯                     (P.erase 4567) f h11P,
            ← 𝒯                     ((P.erase 4567).erase 11) f h23P]
      rw [abundancy_eq_prod ha_pos P hk_pf (fun p hp => (𝒞.mp                 hp).2),
          CA15_abundancy, hsplit, hsplit]
      have hrest : ∏ p ∈ P', primeAbund p (k.factorization p) ≤
          ∏ p ∈ P', primeAbund p (c15 p) := by
        refine 𝒵                  
          (fun p hp => (primeAbund_pos (𝒞.mp                
            (𝒢                       (𝒢                       (𝒢                       hp)))).2.two_le _).le)
          (fun p hp => ?_)
        have hne23 : p ≠ 23 := (𝒥.mp                hp).1
        have hp2 := (𝒥.mp                hp).2
        have hne11 : p ≠ 11 := (𝒥.mp                hp2).1
        have hp3 := (𝒥.mp                hp2).2
        have hpf := 𝒞.mp                 (𝒢                       hp3)
        refine primeAbund_mono hpf.2.two_le ?_
        by_cases hle4567 : p ≤ 4567
        · exact hub_other p hpf.2 hle4567 hne11 hne23
        · rw [hfac_ge_4567 p hpf.2 (by omega)]; exact 𝓁           _
      have h4567_eq : primeAbund 4567 (k.factorization 4567) * stepRatio 4567 0 =
          primeAbund 4567 (c15 4567) := by
        rw [hfac_4567, show c15 4567 = 1 by decide, ← primeAbund_succ hp4567.two_le]
      have h11_le : primeAbund 11 (k.factorization 11) ≤ primeAbund 11 (c15 11) * stepRatio 11 3 := by
        rw [show c15 11 = 3 by decide, ← primeAbund_succ (by decide)]
        exact primeAbund_mono (by decide) h11_ub
      have h23_le : primeAbund 23 (k.factorization 23) ≤ primeAbund 23 (c15 23) * stepRatio 23 2 := by
        rw [show c15 23 = 2 by decide, ← primeAbund_succ (by decide)]
        exact primeAbund_mono (by decide) h23_ub
      have h4567_pos := primeAbund_pos hp4567.two_le (c15 4567)
      have h11_pos := primeAbund_pos (by decide : 2 ≤ 11) (k.factorization 11)
      have h23_pos := primeAbund_pos (by decide : 2 ≤ 23) (k.factorization 23)
      have hrest_pos : 0 ≤ ∏ p ∈ P', primeAbund p (k.factorization p) :=
        𝓆                  fun p hp => (primeAbund_pos (𝒞.mp                
          (𝒢                       (𝒢                       (𝒢                       hp)))).2.two_le _).le
      have hprod11_23 : primeAbund 11 (k.factorization 11) * primeAbund 23 (k.factorization 23) ≤
          (primeAbund 11 (c15 11) * stepRatio 11 3) * (primeAbund 23 (c15 23) * stepRatio 23 2) :=
        mul_le_mul h11_le h23_le h23_pos.le
          (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) _)).le
      have hRHS_pos : 0 ≤ primeAbund 4567 (c15 4567) *
          ((primeAbund 11 (c15 11) * stepRatio 11 3) * (primeAbund 23 (c15 23) * stepRatio 23 2)) :=
        (mul_pos (primeAbund_pos hp4567.two_le _)
          (mul_pos (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) 3))
            (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) 2)))).le
      calc primeAbund 4567 (k.factorization 4567) * (primeAbund 11 (k.factorization 11) *
            (primeAbund 23 (k.factorization 23) * ∏ p ∈ P', primeAbund p (k.factorization p))) *
            stepRatio 4567 0
          = (primeAbund 4567 (k.factorization 4567) * stepRatio 4567 0) *
            (primeAbund 11 (k.factorization 11) * primeAbund 23 (k.factorization 23)) *
            ∏ p ∈ P', primeAbund p (k.factorization p) := by ring
        _ = primeAbund 4567 (c15 4567) *
            (primeAbund 11 (k.factorization 11) * primeAbund 23 (k.factorization 23)) *
            ∏ p ∈ P', primeAbund p (k.factorization p) := by rw [h4567_eq]
        _ ≤ primeAbund 4567 (c15 4567) *
            ((primeAbund 11 (c15 11) * stepRatio 11 3) * (primeAbund 23 (c15 23) * stepRatio 23 2)) *
            ∏ p ∈ P', primeAbund p (k.factorization p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod11_23 h4567_pos.le) hrest_pos
        _ ≤ primeAbund 4567 (c15 4567) *
            ((primeAbund 11 (c15 11) * stepRatio 11 3) * (primeAbund 23 (c15 23) * stepRatio 23 2)) *
            ∏ p ∈ P', primeAbund p (c15 p) :=
            mul_le_mul_of_nonneg_left hrest hRHS_pos
        _ = primeAbund 4567 (c15 4567) * (primeAbund 11 (c15 11) *
            (primeAbund 23 (c15 23) * ∏ p ∈ P', primeAbund p (c15 p))) *
            (stepRatio 11 3 * stepRatio 23 2) := by ring
    have hab_ge : (15 : ℝ) ≤ abundancy k := abundancy_ge_of_mul_le ha_pos ha_sig
    have hpos_sr : 0 < stepRatio 11 3 * stepRatio 23 2 :=
      mul_pos (stepRatio_pos (by decide) 3) (stepRatio_pos (by decide) 2)
    have hle15 := le_trans (mul_le_mul_of_nonneg_right hab_ge (stepRatio_pos hp4567.two_le 0).le)
      (le_trans hab_le (mul_le_mul_of_nonneg_right CA15_abundancy_le hpos_sr.le))
    have hsr4567 : stepRatio 4567 0 = (4568 : ℝ) / 4567 := by
      unfold stepRatio; norm_num
    have hsr11 : stepRatio 11 3 = ((11 : ℝ) ^ 5 - 1) / (11 * ((11 : ℝ) ^ 4 - 1)) := by
      unfold stepRatio; norm_num
    have hsr23 : stepRatio 23 2 = ((23 : ℝ) ^ 4 - 1) / (23 * ((23 : ℝ) ^ 3 - 1)) := by
      unfold stepRatio; norm_num
    rw [hsr4567, hsr11, hsr23] at hle15
    unfold scale at hle15
    norm_num at hle15

/-! ## Part 7: Proof that `¬ (2 ^ 15 ∣ a 16)` -/

private def c16 (p : ℕ) : ℕ :=
  if p = 2 then 15
  else if p = 3 then 9
  else if p = 5 then 6
  else if p = 7 then 5
  else if p = 11 then 4
  else if p ≤ 23 then 3
  else if p ≤ 113 then 2
  else if p ≤ 8011 then 1
  else 0

private def k16Exp (p : ℕ) : ℕ :=
  if p = 2 then 14 else c16 p

private lemma k16_lo_cert :
    16 * scale ≤ loopBlocks (stepLoFn k16Exp) 0 100 81 scale := by
  decide +kernel

private lemma ca16_hi_cert :
    loopBlocks (stepHiFn c16) 0 100 81 scale ≤ 16000268712588 := by
  decide +kernel

private def CA16 : ℕ := natFromExp c16 8100
private def K16 : ℕ := natFromExp k16Exp 8100

private lemma CA16_pos : 0 < CA16 := natFromExp_pos c16 8100
private lemma K16_pos : 0 < K16 := natFromExp_pos k16Exp 8100
private lemma CA16_factorization (p : ℕ) :
    CA16.factorization p = if p < 8100 ∧ p.Prime then c16 p else 0 :=
  factorization_natFromExp c16 8100 p
private lemma K16_factorization (p : ℕ) :
    K16.factorization p = if p < 8100 ∧ p.Prime then k16Exp p else 0 :=
  factorization_natFromExp k16Exp 8100 p
private lemma CA16_abundancy :
    abundancy CA16 = ∏ p ∈ (𝒩            8100).filter 𝒦        , primeAbund p (c16 p) :=
  abundancy_natFromExp c16 8100
private lemma K16_abundancy :
    abundancy K16 = ∏ p ∈ (𝒩            8100).filter 𝒦        , primeAbund p (k16Exp p) :=
  abundancy_natFromExp k16Exp 8100

private lemma K16_valid : 0 < K16 ∧ 16 * K16 ≤ sigma K16 := by
  refine ⟨K16_pos, ?_⟩
  have hlo := loopBlocks_lo_le_prod k16Exp 81 (by decide)
  have hcert : (16 : ℝ) ≤ (loopBlocks (stepLoFn k16Exp) 0 100 81 scale : ℝ) / (scale : ℝ) := by
    rw [le_div_iff₀ scale_pos]
    exact_mod_cast k16_lo_cert
  have hab : (16 : ℝ) ≤ abundancy K16 := by
    rw [K16_abundancy]
    exact le_trans hcert hlo
  unfold abundancy at hab
  rw [le_div_iff₀ (𝒾.mpr            K16_pos)] at hab
  exact_mod_cast hab

private lemma CA16_abundancy_le : abundancy CA16 ≤ (16000268712588 : ℝ) / (scale : ℝ) := by
  rw [CA16_abundancy]
  have hhi := prod_le_loopBlocks_hi c16 81 (by decide)
  have hcert : (loopBlocks (stepHiFn c16) 0 100 81 scale : ℝ) / (scale : ℝ) ≤
      (16000268712588 : ℝ) / (scale : ℝ) := by
    apply div_le_div_of_nonneg_right _ scale_pos.le
    exact_mod_cast ca16_hi_cert
  exact le_trans hhi hcert

private lemma K16_mul_2 : K16 * 2 = CA16 := by
  refine nat_eq_of_factorization_eq (𝒳               K16_pos.ne' (by decide)) CA16_pos.ne' ?_
  intro p
  rw [𝒪                     K16_pos.ne' (by decide),
      Finsupp.coe_add, Pi.add_apply,
      K16_factorization, CA16_factorization,
      (by decide : 𝒦         2).factorization, Finsupp.single_apply]
  by_cases hp : p < 8100 ∧ p.Prime
  · rw [if_pos hp, if_pos hp]
    unfold k16Exp c16
    by_cases h2 : p = 2
    · subst h2; norm_num
    · simp [h2, Ne.symm h2]
  · rw [if_neg hp, if_neg hp]
    have h2 : 2 ≠ p := fun h => hp ⟨by omega, by subst h; decide⟩
    simp [h2]

private lemma gap16_lt :
    (𝒜        (K16 : ℝ) - 𝒜        (CA16 : ℝ)) +
      (72040 : ℝ) * (𝒜        (abundancy CA16) - 𝒜        16) < 0.52 := by
  have hK16_pos : (0 : ℝ) < K16 := 𝒾.mpr            K16_pos
  have hCA16_pos : (0 : ℝ) < CA16 := 𝒾.mpr            CA16_pos
  have hlog_ratio : 𝒜        (K16 : ℝ) - 𝒜        (CA16 : ℝ) = -𝒜        2 := by
    have hmul : (K16 : ℝ) * 2 = (CA16 : ℝ) := by exact_mod_cast K16_mul_2
    have h1 := congrArg 𝒜        hmul
    rw [𝒰            hK16_pos.ne' (by norm_num)] at h1
    linarith
  have hCA_ab_pos : 0 < abundancy CA16 := by
    rw [CA16_abundancy]
    exact 𝓊               fun p hp => primeAbund_pos (𝒞.mp                 hp).2.two_le _
  have hlog_ex : 𝒜        (abundancy CA16) - 𝒜        16 ≤
      (16000268712588 / (16 * (scale : ℝ))) - 1 := by
    rw [← 𝓎            hCA_ab_pos.ne' (by norm_num)]
    have hdiv_le : abundancy CA16 / 16 ≤ 16000268712588 / (16 * (scale : ℝ)) := by
      have h := CA16_abundancy_le
      have hs : (0 : ℝ) < scale := scale_pos
      rw [div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) hs)]
      rw [le_div_iff₀ hs] at h
      linarith
    calc 𝒜        (abundancy CA16 / 16)
        ≤ 𝒜        (16000268712588 / (16 * (scale : ℝ))) :=
          𝒶               (div_pos hCA_ab_pos (by norm_num)) hdiv_le
      _ ≤ 16000268712588 / (16 * (scale : ℝ)) - 1 :=
          𝒽                          (by unfold scale; norm_num)
  rw [hlog_ratio]
  unfold scale at hlog_ex
  linarith [log_2_bounds.1]

-- Individual costUp / costDown lower bounds for M = 72040
private lemma c16_up_2 : (0.142 : ℝ) ≤ costUp 72040 2 15 :=
  costUp_ge_of_bound (by decide) log_2_bounds.1 (by norm_num)
private lemma c16_up_2_16 : (0.415 : ℝ) ≤ costUp 72040 2 16 :=
  costUp_ge_of_bound (by decide) log_2_bounds.1 (by norm_num)
private lemma c16_dn_2 : (0 : ℝ) ≤ costDown 72040 2 15 :=
  costDown_ge_of_bound (by decide) (by decide) log_2_bounds.2 (by norm_num)
private lemma c16_up_3 : (0.284 : ℝ) ≤ costUp 72040 3 9 :=
  costUp_ge_of_bound (by decide) log_3_bounds.1 (by norm_num)
private lemma c16_up_3_10 : (0.52 : ℝ) ≤ costUp 72040 3 10 :=
  costUp_ge_of_bound (by decide) log_3_bounds.1 (by norm_num)
private lemma c16_dn_3 : (0.52 : ℝ) ≤ costDown 72040 3 9 :=
  costDown_ge_of_bound (by decide) (by decide) log_3_bounds.2 (by norm_num)
private lemma c16_up_5 : (0.52 : ℝ) ≤ costUp 72040 5 6 :=
  costUp_ge_of_bound (by decide) log_5_bounds.1 (by norm_num)
private lemma c16_dn_5 : (0.52 : ℝ) ≤ costDown 72040 5 6 :=
  costDown_ge_of_bound (by decide) (by decide) log_5_bounds.2 (by norm_num)
private lemma c16_up_7 : (0.52 : ℝ) ≤ costUp 72040 7 5 :=
  costUp_ge_of_bound (by decide) log_7_bounds.1 (by norm_num)
private lemma c16_dn_7 : (0.52 : ℝ) ≤ costDown 72040 7 5 :=
  costDown_ge_of_bound (by decide) (by decide) log_7_bounds.2 (by norm_num)
private lemma c16_up_11 : (0.52 : ℝ) ≤ costUp 72040 11 4 :=
  costUp_ge_of_bound (by decide) log_11_bounds.1 (by norm_num)
private lemma c16_dn_11 : (0.52 : ℝ) ≤ costDown 72040 11 4 :=
  costDown_ge_of_bound (by decide) (by decide) log_11_bounds.2 (by norm_num)
private lemma c16_up_13 : (0.235 : ℝ) ≤ costUp 72040 13 3 :=
  costUp_ge_of_bound (by decide) log_13_bounds.1 (by norm_num)
private lemma c16_up_13_4 : (0.52 : ℝ) ≤ costUp 72040 13 4 :=
  costUp_ge_of_bound (by decide) log_13_bounds.1 (by norm_num)
private lemma c16_up_17 : (0.52 : ℝ) ≤ costUp 72040 17 3 :=
  costUp_ge_of_bound (by decide) log_17_bounds.1 (by norm_num)
private lemma c16_dn_23 : (0.52 : ℝ) ≤ costDown 72040 23 3 :=
  costDown_ge_of_bound (by decide) (by decide) log_23_bounds.2 (by norm_num)
private lemma c16_up_29 : (0.514 : ℝ) ≤ costUp 72040 29 2 :=
  costUp_ge_of_bound (by decide) log_29_bounds.1 (by norm_num)
private lemma c16_up_29_3 : (0.52 : ℝ) ≤ costUp 72040 29 3 :=
  costUp_ge_of_bound (by decide) log_29_bounds.1 (by norm_num)
private lemma c16_up_31 : (0.52 : ℝ) ≤ costUp 72040 31 2 :=
  costUp_ge_of_bound (by decide) log_31_bounds.1 (by norm_num)
private lemma c16_dn_113 : (0.52 : ℝ) ≤ costDown 72040 113 2 :=
  costDown_ge_of_bound (by decide) (by decide) log_113_bounds.2 (by norm_num)
private lemma c16_up_127 : (0.411 : ℝ) ≤ costUp 72040 127 1 :=
  costUp_ge_of_bound (by decide) log_127_bounds.1 (by norm_num)
private lemma c16_up_127_2 : (0.52 : ℝ) ≤ costUp 72040 127 2 :=
  costUp_ge_of_bound (by decide) log_127_bounds.1 (by norm_num)
private lemma c16_up_131 : (0.52 : ℝ) ≤ costUp 72040 131 1 :=
  costUp_ge_of_bound (by decide) log_131_bounds.1 (by norm_num)
private lemma c16_dn_8011 : (0 : ℝ) ≤ costDown 72040 8011 1 :=
  costDown_ge_of_bound (by decide) (by decide) log_8011_bounds.2 (by norm_num)
private lemma c16_up_8017 : (0 : ℝ) ≤ costUp 72040 8017 0 :=
  costUp_ge_of_bound (by decide) log_8017_bounds.1 (by norm_num)

private lemma no_prime_114_126 : ∀ p : ℕ, 113 < p → p < 127 → ¬ p.Prime := by
  intro p h1 h2; have hdec : ∀ d < 13, ¬ (114 + d).Prime := by decide
  have := hdec (p - 114) (by omega); rwa [show 114 + (p - 114) = p by omega] at this
private lemma no_prime_128_130 : ∀ p : ℕ, 127 < p → p < 131 → ¬ p.Prime := by
  intro p h1 h2; have hdec : ∀ d < 3, ¬ (128 + d).Prime := by decide
  have := hdec (p - 128) (by omega); rwa [show 128 + (p - 128) = p by omega] at this
private lemma no_prime_14_16 : ∀ p : ℕ, 13 < p → p < 17 → ¬ p.Prime := by
  intro p h1 h2; have hdec : ∀ d < 3, ¬ (14 + d).Prime := by decide
  have := hdec (p - 14) (by omega); rwa [show 14 + (p - 14) = p by omega] at this
private lemma no_prime_8012_8016 : ∀ p : ℕ, 8011 < p → p < 8017 → ¬ p.Prime := by
  intro p h1 h2 hp
  have hf : isPrimeFast p = true := (isPrimeFast_iff (by omega)).mpr hp
  have hdec : ∀ d < 5, isPrimeFast (8012 + d) = false := by decide
  have h0 := hdec (p - 8012) (by omega)
  rw [show 8012 + (p - 8012) = p by omega] at h0
  rw [hf] at h0
  exact 𝓧                h0

private lemma c16_cost_nonneg {p : ℕ} (hp : p.Prime) (e : ℕ) :
    0 ≤ phi 72040 p e - phi 72040 p (c16 p) := by
  apply phi_sub_nonneg hp.two_le
  · unfold c16
    split_ifs with h2 h3 h5 h7 h11 h23 h113 h8011
    · subst h2; linarith [c16_up_2]
    · subst h3; linarith [c16_up_3]
    · subst h5; linarith [c16_up_5]
    · subst h7; linarith [c16_up_7]
    · subst h11; linarith [c16_up_11]
    · have hp13 : 13 ≤ p := by
        by_contra hlt; push Not at hlt
        have hdec : ∀ q < 13, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by decide
        rcases hdec p hlt hp with rfl | rfl | rfl | rfl | rfl <;> omega
      exact le_trans (by linarith [c16_up_13]) (costUp_mono_prime (by decide) hp13 3)
    · have hp29 : 29 ≤ p := by
        by_contra hlt; push Not at hlt
        exact no_prime_24_28 p (by omega) hlt hp
      exact le_trans (by linarith [c16_up_29]) (costUp_mono_prime (by decide) hp29 2)
    · have hp127 : 127 ≤ p := by
        by_contra hlt; push Not at hlt
        exact no_prime_114_126 p (by omega) hlt hp
      exact le_trans (by linarith [c16_up_127]) (costUp_mono_prime (by decide) hp127 1)
    · have hp8017 : 8017 ≤ p := by
        by_contra hlt; push Not at hlt
        exact no_prime_8012_8016 p (by omega) hlt hp
      exact le_trans c16_up_8017 (costUp_mono_prime (by decide) hp8017 0)
  · unfold c16
    split_ifs with h2 h3 h5 h7 h11 h23 h113 h8011
    · right; subst h2; exact c16_dn_2
    · right; subst h3; linarith [c16_dn_3]
    · right; subst h5; linarith [c16_dn_5]
    · right; subst h7; linarith [c16_dn_7]
    · right; subst h11; linarith [c16_dn_11]
    · right; exact le_trans (by linarith [c16_dn_23]) (costDown_anti_prime hp.two_le h23 3)
    · right; exact le_trans (by linarith [c16_dn_113]) (costDown_anti_prime hp.two_le h113 2)
    · right; exact le_trans c16_dn_8011 (costDown_anti_prime hp.two_le h8011 1)
    · left; rfl

private lemma not_two_pow_15_dvd_a16 : ¬ (2 ^ 15 ∣ a 16) := by
  have hne : {m : ℕ | 0 < m ∧ 16 * m ≤ sigma m}.Nonempty := ⟨K16, K16_valid⟩
  have hmem : 0 < a 16 ∧ 16 * a 16 ≤ sigma (a 16) := 𝓮            hne
  have ha_pos : 0 < a 16 := hmem.1
  have ha_sig : 16 * a 16 ≤ sigma (a 16) := hmem.2
  have ha_min : ∀ m : ℕ, 0 < m → 16 * m ≤ sigma m → a 16 ≤ m :=
    fun m hm1 hm2 => 𝓱           ⟨hm1, hm2⟩
  have ha_le : a 16 ≤ K16 := ha_min K16 K16_valid.1 K16_valid.2
  intro hdvd2
  have h2ge15 : 15 ≤ (a 16).factorization 2 :=
    ((by decide : 𝒦         2).pow_dvd_iff_le_factorization ha_pos.ne').mp hdvd2
  set k := a 16
  set S := k.primeFactors ∪ (𝒩            8100).filter 𝒦        
  have hSp : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases 𝓉.mp                hp with h1 | h2
    · exact 𝒷                             h1
    · exact (𝒞.mp                 h2).2
  have hterm_nn : ∀ p ∈ S, 0 ≤ phi 72040 p (k.factorization p) - phi 72040 p (c16 p) :=
    fun p hp => c16_cost_nonneg (hSp p hp) _
  have hsum_lt : ∑ p ∈ S, (phi 72040 p (k.factorization p) - phi 72040 p (c16 p)) < 0.52 := by
    have hgap := lagrangian_gap_bound (M := 72040) (n := 16) (k := k) (k₀ := K16) (N := 8100)
      (c := c16) ha_pos (by decide) ha_le ha_sig (fun p hp => by unfold c16; split_ifs <;> omega)
    exact lt_of_le_of_lt hgap gap16_lt
  have hsingle : ∀ p ∈ S, phi 72040 p (k.factorization p) - phi 72040 p (c16 p) < 0.52 :=
    fun p hp => lt_of_le_of_lt (𝓘                    hterm_nn hp) hsum_lt
  have hpair : ∀ p q : ℕ, p ∈ S → q ∈ S → p ≠ q →
      (phi 72040 p (k.factorization p) - phi 72040 p (c16 p)) +
      (phi 72040 q (k.factorization q) - phi 72040 q (c16 q)) < 0.52 := by
    intro p q hp hq hpq
    have hsub : ({p, q} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [𝓂                , 𝓋                   ] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := 𝓌                                     hsub (fun x hx _ => hterm_nn x hx)
    rw [𝓣               hpq] at hle
    exact lt_of_le_of_lt hle hsum_lt
  have hmemS : ∀ p : ℕ, p < 8100 → p.Prime → p ∈ S := fun p hlt hp =>
    𝓗                      _ (𝒞.mpr                 ⟨𝒬.mpr                hlt, hp⟩)
  -- Every prime p <= 113 satisfies c16 p <= k.factorization p!
  have hlb_113 : ∀ p : ℕ, p.Prime → p ≤ 113 → c16 p ≤ k.factorization p := by
    intro p hp hp113
    by_cases h2 : p = 2
    · subst h2; have : c16 2 = 15 := (by decide); omega
    · by_contra hlt; push Not at hlt
      have h2' := hsingle p (hmemS p (by omega) hp)
      have hc_dn_big : (0.52 : ℝ) ≤ costDown 72040 p (c16 p) := by
        unfold c16
        rw [if_neg h2]
        by_cases h3 : p = 3
        · subst h3; rw [if_pos rfl]; exact c16_dn_3
        · rw [if_neg h3]
          by_cases h5 : p = 5
          · subst h5; rw [if_pos rfl]; exact c16_dn_5
          · rw [if_neg h5]
            by_cases h7 : p = 7
            · subst h7; rw [if_pos rfl]; exact c16_dn_7
            · rw [if_neg h7]
              by_cases h11 : p = 11
              · subst h11; rw [if_pos rfl]; exact c16_dn_11
              · rw [if_neg h11]
                by_cases h23 : p ≤ 23
                · rw [if_pos h23]
                  exact le_trans c16_dn_23 (costDown_anti_prime hp.two_le h23 3)
                · rw [if_neg h23, if_pos hp113]
                  exact le_trans c16_dn_113 (costDown_anti_prime hp.two_le hp113 2)
      have h1 := phi_sub_ge_costDown (M := 72040) (p := p) (c := c16 p) (e := k.factorization p)
        hp.two_le (by linarith) (by omega)
      linarith
  have hp8011 : 𝒦         8011 := (isPrimeFast_iff (by decide)).mp (by decide)
  by_cases hd8011 : 8011 ∣ k
  · -- Case 1: 8011 ∣ k => CA16 ∣ k => 2 * K16 <= k, contradicting k <= K16!
    have hfac_8011 : 1 ≤ k.factorization 8011 :=
      (hp8011.dvd_iff_one_le_factorization ha_pos.ne').mp hd8011
    have hdvd : CA16 ∣ k := by
      rw [← 𝒱                            CA16_pos.ne' ha_pos.ne']
      intro p
      rw [CA16_factorization]
      by_cases hp : p < 8100 ∧ p.Prime
      · rw [if_pos hp]
        by_cases hle8011 : p ≤ 8011
        · by_cases hle113 : p ≤ 113
          · exact hlb_113 p hp.2 hle113
          · have hc1 : c16 p = 1 := by unfold c16; split_ifs <;> omega
            rw [hc1]
            rcases eq_or_lt_of_le hle8011 with rfl | hlt
            · exact hfac_8011
            · exact le_trans hfac_8011
                (factorization_anti_of_minimal ha_pos ha_sig ha_min hp.2 hp8011 hlt)
        · have hc0 : c16 p = 0 := by unfold c16; split_ifs <;> omega
          omega
      · rw [if_neg hp]; exact 𝓁           _
    have hle := 𝒸             ha_pos hdvd
    exact lt_contradiction_double ha_le hle K16_mul_2 K16_pos
  · -- Case 2: ¬ (8011 ∣ k) => v_q(k) = 0 for all q >= 8011
    have hfac_8011 : k.factorization 8011 = 0 := 𝒿                                    hd8011
    have hfac_ge_8011 : ∀ p : ℕ, p.Prime → 8011 ≤ p → k.factorization p = 0 := by
      intro p hp hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact hfac_8011
      · have hmono := factorization_anti_of_minimal ha_pos ha_sig ha_min hp8011 hp hlt
        omega
    have hk_pf : k.primeFactors ⊆ (𝒩            8100).filter 𝒦         := by
      intro p hp
      have h1 := 𝓅.mp                    hp
      have hpos : 0 < k.factorization p := (h1.1.dvd_iff_one_le_factorization h1.2.2).mp h1.2.1
      have hlt : p < 8011 := by
        by_contra hge; push Not at hge
        have := hfac_ge_8011 p h1.1 hge; omega
      exact 𝒞.mpr                 ⟨𝒬.mpr                (by omega), h1.1⟩
    -- Upper bounds on exponents
    have h2_ub : k.factorization 2 ≤ 16 := by
      by_contra hgt; push Not at hgt
      have h1 := phi_sub_ge_costUp_two (M := 72040) (p := 2) (c := 15) (e := k.factorization 2)
        (by decide) (by linarith [c16_up_2]) (by omega)
      have h2 := hsingle 2 (hmemS 2 (by decide) (by decide))
      have hc : c16 2 = 15 := by decide
      rw [hc] at h2
      linarith [c16_up_2, c16_up_2_16]
    have h3_ub : k.factorization 3 ≤ 10 := by
      by_contra hgt; push Not at hgt
      have h1 := phi_sub_ge_costUp_two (M := 72040) (p := 3) (c := 9) (e := k.factorization 3)
        (by decide) (by linarith [c16_up_3]) (by omega)
      have h2 := hsingle 3 (hmemS 3 (by decide) (by decide))
      have hc : c16 3 = 9 := by decide
      rw [hc] at h2
      linarith [c16_up_3, c16_up_3_10]
    have h13_ub : k.factorization 13 ≤ 4 := by
      by_contra hgt; push Not at hgt
      have h1 := phi_sub_ge_costUp_two (M := 72040) (p := 13) (c := 3) (e := k.factorization 13)
        (by decide) (by linarith [c16_up_13]) (by omega)
      have h2 := hsingle 13 (hmemS 13 (by decide) (by decide))
      have hc : c16 13 = 3 := by decide
      rw [hc] at h2
      linarith [c16_up_13, c16_up_13_4]
    have h29_ub : k.factorization 29 ≤ 3 := by
      by_contra hgt; push Not at hgt
      have h1 := phi_sub_ge_costUp_two (M := 72040) (p := 29) (c := 2) (e := k.factorization 29)
        (by decide) (by linarith [c16_up_29]) (by omega)
      have h2 := hsingle 29 (hmemS 29 (by decide) (by decide))
      have hc : c16 29 = 2 := by decide
      rw [hc] at h2
      linarith [c16_up_29, c16_up_29_3]
    have h127_ub : k.factorization 127 ≤ 2 := by
      by_contra hgt; push Not at hgt
      have h1 := phi_sub_ge_costUp_two (M := 72040) (p := 127) (c := 1) (e := k.factorization 127)
        (by decide) (by linarith [c16_up_127]) (by omega)
      have h2 := hsingle 127 (hmemS 127 (by decide) (by decide))
      have hc : c16 127 = 1 := by decide
      rw [hc] at h2
      linarith [c16_up_127, c16_up_127_2]
    have hub_other : ∀ p : ℕ, p.Prime → p ≤ 8011 →
        p ≠ 2 → p ≠ 3 → p ≠ 13 → p ≠ 29 → p ≠ 127 → k.factorization p ≤ c16 p := by
      intro p hp hp8011 h2 h3 h13 h29 h127
      by_contra hgt; push Not at hgt
      have h2' := hsingle p (hmemS p (by omega) hp)
      have hc_up_big : (0.52 : ℝ) ≤ costUp 72040 p (c16 p) := by
        unfold c16
        rw [if_neg h2, if_neg h3]
        by_cases h5 : p = 5
        · subst h5; rw [if_pos rfl]; exact c16_up_5
        · rw [if_neg h5]
          by_cases h7 : p = 7
          · subst h7; rw [if_pos rfl]; exact c16_up_7
          · rw [if_neg h7]
            by_cases h11 : p = 11
            · subst h11; rw [if_pos rfl]; exact c16_up_11
            · rw [if_neg h11]
              by_cases h23 : p ≤ 23
              · rw [if_pos h23]
                have hp17 : 17 ≤ p := by
                  by_contra hlt; push Not at hlt
                  by_cases h13' : p < 13
                  · have hdec : ∀ q < 13, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by decide
                    rcases hdec p h13' hp with rfl | rfl | rfl | rfl | rfl <;> omega
                  · exact no_prime_14_16 p (by omega) hlt hp
                exact le_trans c16_up_17 (costUp_mono_prime (by decide) hp17 3)
              · rw [if_neg h23]
                by_cases h113 : p ≤ 113
                · rw [if_pos h113]
                  have hp31 : 31 ≤ p := by
                    by_contra hlt; push Not at hlt
                    by_cases h29' : p < 29
                    · exact no_prime_24_28 p (by omega) h29' hp
                    · have : p = 30 := by omega
                      subst this; exact (by decide : ¬ 𝒦         30) hp
                  exact le_trans c16_up_31 (costUp_mono_prime (by decide) hp31 2)
                · rw [if_neg h113, if_pos hp8011]
                  have hp131 : 131 ≤ p := by
                    by_contra hlt; push Not at hlt
                    by_cases h127' : p < 127
                    · exact no_prime_114_126 p (by omega) h127' hp
                    · exact no_prime_128_130 p (by omega) hlt hp
                  exact le_trans c16_up_131 (costUp_mono_prime (by decide) hp131 1)
      have h1 := phi_sub_ge_costUp (M := 72040) (p := p) (c := c16 p) (e := k.factorization p)
        hp.two_le (by linarith) hgt
      linarith
    have hab_ge : (16 : ℝ) ≤ abundancy k := abundancy_ge_of_mul_le ha_pos ha_sig
    -- Split into 3 subcases: v_29 = 3, v_127 = 2, or (v_29 <= 2 ∧ v_127 <= 1)
    by_cases h29eq3 : k.factorization 29 = 3
    · -- Subcase 2a: v_29 = 3 forces v_2 <= 15, v_3 <= 9, v_13 <= 3, v_127 <= 1
      have hc29 : (0.514 : ℝ) ≤ phi 72040 29 (k.factorization 29) - phi 72040 29 (c16 29) := by
        have hc : c16 29 = 2 := by decide
        rw [hc]
        exact le_trans c16_up_29 (phi_sub_ge_costUp (by decide) (by linarith [c16_up_29]) (by omega))
      have h2le : k.factorization 2 ≤ 15 := by
        by_contra hgt; push Not at hgt
        have hc2 : (0.142 : ℝ) ≤ phi 72040 2 (k.factorization 2) - phi 72040 2 (c16 2) := by
          have hc : c16 2 = 15 := by decide
          rw [hc]; exact le_trans c16_up_2 (phi_sub_ge_costUp (by decide) (by linarith [c16_up_2]) hgt)
        have hp := hpair 29 2 (hmemS 29 (by decide) (by decide)) (hmemS 2 (by decide) (by decide)) (by decide)
        linarith
      have h3le : k.factorization 3 ≤ 9 := by
        by_contra hgt; push Not at hgt
        have hc3 : (0.284 : ℝ) ≤ phi 72040 3 (k.factorization 3) - phi 72040 3 (c16 3) := by
          have hc : c16 3 = 9 := by decide
          rw [hc]; exact le_trans c16_up_3 (phi_sub_ge_costUp (by decide) (by linarith [c16_up_3]) hgt)
        have hp := hpair 29 3 (hmemS 29 (by decide) (by decide)) (hmemS 3 (by decide) (by decide)) (by decide)
        linarith
      have h13le : k.factorization 13 ≤ 3 := by
        by_contra hgt; push Not at hgt
        have hc13 : (0.235 : ℝ) ≤ phi 72040 13 (k.factorization 13) - phi 72040 13 (c16 13) := by
          have hc : c16 13 = 3 := by decide
          rw [hc]; exact le_trans c16_up_13 (phi_sub_ge_costUp (by decide) (by linarith [c16_up_13]) hgt)
        have hp := hpair 29 13 (hmemS 29 (by decide) (by decide)) (hmemS 13 (by decide) (by decide)) (by decide)
        linarith
      have h127le : k.factorization 127 ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hc127 : (0.411 : ℝ) ≤ phi 72040 127 (k.factorization 127) - phi 72040 127 (c16 127) := by
          have hc : c16 127 = 1 := by decide
          rw [hc]; exact le_trans c16_up_127 (phi_sub_ge_costUp (by decide) (by linarith [c16_up_127]) hgt)
        have hp := hpair 29 127 (hmemS 29 (by decide) (by decide)) (hmemS 127 (by decide) (by decide)) (by decide)
        linarith
      have hab_le : abundancy k * stepRatio 8011 0 ≤ abundancy CA16 * stepRatio 29 2 := by
        set P := (𝒩            8100).filter 𝒦        
        have h8011P : 8011 ∈ P := 𝒞.mpr                 ⟨𝒬.mpr                (by decide), hp8011⟩
        have h29P : 29 ∈ P.erase 8011 := 𝒥.mpr                ⟨by decide,
          𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩
        set P' := (P.erase 8011).erase 29
        have hsplit : ∀ f : ℕ → ℝ, (∏ p ∈ P, f p) = f 8011 * (f 29 * ∏ p ∈ P', f p) := by
          intro f
          rw [← 𝒯                     P f h8011P, ← 𝒯                     (P.erase 8011) f h29P]
        rw [abundancy_eq_prod ha_pos P hk_pf (fun p hp => (𝒞.mp                 hp).2),
            CA16_abundancy, hsplit, hsplit]
        have hrest : ∏ p ∈ P', primeAbund p (k.factorization p) ≤
            ∏ p ∈ P', primeAbund p (c16 p) := by
          refine 𝒵                  
            (fun p hp => (primeAbund_pos (𝒞.mp                
              (𝒢                       (𝒢                       hp))).2.two_le _).le)
            (fun p hp => ?_)
          have hne29 : p ≠ 29 := (𝒥.mp                hp).1
          have hpf := 𝒞.mp                 (𝒢                       (𝒥.mp                hp).2)
          refine primeAbund_mono hpf.2.two_le ?_
          by_cases hle8011 : p ≤ 8011
          · by_cases h2 : p = 2
            · subst h2; have : c16 2 = 15 := (by decide); omega
            · by_cases h3 : p = 3
              · subst h3; have : c16 3 = 9 := (by decide); omega
              · by_cases h13 : p = 13
                · subst h13; have : c16 13 = 3 := (by decide); omega
                · by_cases h127 : p = 127
                  · subst h127; have : c16 127 = 1 := (by decide); omega
                  · exact hub_other p hpf.2 hle8011 h2 h3 h13 hne29 h127
          · rw [hfac_ge_8011 p hpf.2 (by omega)]; exact 𝓁           _
        have h8011_eq : primeAbund 8011 (k.factorization 8011) * stepRatio 8011 0 =
            primeAbund 8011 (c16 8011) := by
          rw [hfac_8011, show c16 8011 = 1 by decide, ← primeAbund_succ hp8011.two_le]
        have h29_eq : primeAbund 29 (k.factorization 29) = primeAbund 29 (c16 29) * stepRatio 29 2 := by
          rw [h29eq3, show c16 29 = 2 by decide, ← primeAbund_succ (by decide)]
        have hfac_pos : 0 ≤ primeAbund 8011 (c16 8011) * (primeAbund 29 (c16 29) * stepRatio 29 2) :=
          (mul_pos (primeAbund_pos hp8011.two_le _)
            (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) 2))).le
        calc primeAbund 8011 (k.factorization 8011) * (primeAbund 29 (k.factorization 29) *
              ∏ p ∈ P', primeAbund p (k.factorization p)) * stepRatio 8011 0
            = (primeAbund 8011 (k.factorization 8011) * stepRatio 8011 0) *
              primeAbund 29 (k.factorization 29) * ∏ p ∈ P', primeAbund p (k.factorization p) := by ring
          _ = primeAbund 8011 (c16 8011) * (primeAbund 29 (c16 29) * stepRatio 29 2) *
              ∏ p ∈ P', primeAbund p (k.factorization p) := by rw [h8011_eq, h29_eq]
          _ ≤ primeAbund 8011 (c16 8011) * (primeAbund 29 (c16 29) * stepRatio 29 2) *
              ∏ p ∈ P', primeAbund p (c16 p) := mul_le_mul_of_nonneg_left hrest hfac_pos
          _ = primeAbund 8011 (c16 8011) * (primeAbund 29 (c16 29) *
              ∏ p ∈ P', primeAbund p (c16 p)) * stepRatio 29 2 := by ring
      have hle16 := le_trans (mul_le_mul_of_nonneg_right hab_ge (stepRatio_pos hp8011.two_le 0).le)
        (le_trans hab_le (mul_le_mul_of_nonneg_right CA16_abundancy_le (stepRatio_pos (by decide) 2).le))
      have hsr8011 : stepRatio 8011 0 = (8012 : ℝ) / 8011 := by unfold stepRatio; norm_num
      have hsr29 : stepRatio 29 2 = ((29 : ℝ) ^ 4 - 1) / (29 * ((29 : ℝ) ^ 3 - 1)) := by
        unfold stepRatio; norm_num
      rw [hsr8011, hsr29] at hle16
      unfold scale at hle16
      norm_num at hle16
    · have h29le : k.factorization 29 ≤ 2 := by omega
      by_cases h127eq2 : k.factorization 127 = 2
      · -- Subcase 2b: v_127 = 2 forces v_2 <= 15, v_3 <= 9, v_13 <= 3
        have hc127 : (0.411 : ℝ) ≤ phi 72040 127 (k.factorization 127) - phi 72040 127 (c16 127) := by
          have hc : c16 127 = 1 := by decide
          rw [hc]
          exact le_trans c16_up_127 (phi_sub_ge_costUp (by decide) (by linarith [c16_up_127]) (by omega))
        have h2le : k.factorization 2 ≤ 15 := by
          by_contra hgt; push Not at hgt
          have hc2 : (0.142 : ℝ) ≤ phi 72040 2 (k.factorization 2) - phi 72040 2 (c16 2) := by
            have hc : c16 2 = 15 := by decide
            rw [hc]; exact le_trans c16_up_2 (phi_sub_ge_costUp (by decide) (by linarith [c16_up_2]) hgt)
          have hp := hpair 127 2 (hmemS 127 (by decide) (by decide)) (hmemS 2 (by decide) (by decide)) (by decide)
          linarith
        have h3le : k.factorization 3 ≤ 9 := by
          by_contra hgt; push Not at hgt
          have hc3 : (0.284 : ℝ) ≤ phi 72040 3 (k.factorization 3) - phi 72040 3 (c16 3) := by
            have hc : c16 3 = 9 := by decide
            rw [hc]; exact le_trans c16_up_3 (phi_sub_ge_costUp (by decide) (by linarith [c16_up_3]) hgt)
          have hp := hpair 127 3 (hmemS 127 (by decide) (by decide)) (hmemS 3 (by decide) (by decide)) (by decide)
          linarith
        have h13le : k.factorization 13 ≤ 3 := by
          by_contra hgt; push Not at hgt
          have hc13 : (0.235 : ℝ) ≤ phi 72040 13 (k.factorization 13) - phi 72040 13 (c16 13) := by
            have hc : c16 13 = 3 := by decide
            rw [hc]; exact le_trans c16_up_13 (phi_sub_ge_costUp (by decide) (by linarith [c16_up_13]) hgt)
          have hp := hpair 127 13 (hmemS 127 (by decide) (by decide)) (hmemS 13 (by decide) (by decide)) (by decide)
          linarith
        have hab_le : abundancy k * stepRatio 8011 0 ≤ abundancy CA16 * stepRatio 127 1 := by
          set P := (𝒩            8100).filter 𝒦        
          have h8011P : 8011 ∈ P := 𝒞.mpr                 ⟨𝒬.mpr                (by decide), hp8011⟩
          have h127P : 127 ∈ P.erase 8011 := 𝒥.mpr                ⟨by decide,
            𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩
          set P' := (P.erase 8011).erase 127
          have hsplit : ∀ f : ℕ → ℝ, (∏ p ∈ P, f p) = f 8011 * (f 127 * ∏ p ∈ P', f p) := by
            intro f
            rw [← 𝒯                     P f h8011P, ← 𝒯                     (P.erase 8011) f h127P]
          rw [abundancy_eq_prod ha_pos P hk_pf (fun p hp => (𝒞.mp                 hp).2),
              CA16_abundancy, hsplit, hsplit]
          have hrest : ∏ p ∈ P', primeAbund p (k.factorization p) ≤
              ∏ p ∈ P', primeAbund p (c16 p) := by
            refine 𝒵                  
              (fun p hp => (primeAbund_pos (𝒞.mp                
                (𝒢                       (𝒢                       hp))).2.two_le _).le)
              (fun p hp => ?_)
            have hne127 : p ≠ 127 := (𝒥.mp                hp).1
            have hpf := 𝒞.mp                 (𝒢                       (𝒥.mp                hp).2)
            refine primeAbund_mono hpf.2.two_le ?_
            by_cases hle8011 : p ≤ 8011
            · by_cases h2 : p = 2
              · subst h2; have : c16 2 = 15 := (by decide); omega
              · by_cases h3 : p = 3
                · subst h3; have : c16 3 = 9 := (by decide); omega
                · by_cases h13 : p = 13
                  · subst h13; have : c16 13 = 3 := (by decide); omega
                  · by_cases h29 : p = 29
                    · subst h29; have : c16 29 = 2 := (by decide); omega
                    · exact hub_other p hpf.2 hle8011 h2 h3 h13 h29 hne127
            · rw [hfac_ge_8011 p hpf.2 (by omega)]; exact 𝓁           _
          have h8011_eq : primeAbund 8011 (k.factorization 8011) * stepRatio 8011 0 =
              primeAbund 8011 (c16 8011) := by
            rw [hfac_8011, show c16 8011 = 1 by decide, ← primeAbund_succ hp8011.two_le]
          have h127_eq : primeAbund 127 (k.factorization 127) = primeAbund 127 (c16 127) * stepRatio 127 1 := by
            rw [h127eq2, show c16 127 = 1 by decide, ← primeAbund_succ (by decide)]
          have hfac_pos : 0 ≤ primeAbund 8011 (c16 8011) * (primeAbund 127 (c16 127) * stepRatio 127 1) :=
            (mul_pos (primeAbund_pos hp8011.two_le _)
              (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) 1))).le
          calc primeAbund 8011 (k.factorization 8011) * (primeAbund 127 (k.factorization 127) *
                ∏ p ∈ P', primeAbund p (k.factorization p)) * stepRatio 8011 0
              = (primeAbund 8011 (k.factorization 8011) * stepRatio 8011 0) *
                primeAbund 127 (k.factorization 127) * ∏ p ∈ P', primeAbund p (k.factorization p) := by ring
            _ = primeAbund 8011 (c16 8011) * (primeAbund 127 (c16 127) * stepRatio 127 1) *
                ∏ p ∈ P', primeAbund p (k.factorization p) := by rw [h8011_eq, h127_eq]
            _ ≤ primeAbund 8011 (c16 8011) * (primeAbund 127 (c16 127) * stepRatio 127 1) *
                ∏ p ∈ P', primeAbund p (c16 p) := mul_le_mul_of_nonneg_left hrest hfac_pos
            _ = primeAbund 8011 (c16 8011) * (primeAbund 127 (c16 127) *
                ∏ p ∈ P', primeAbund p (c16 p)) * stepRatio 127 1 := by ring
        have hle16 := le_trans (mul_le_mul_of_nonneg_right hab_ge (stepRatio_pos hp8011.two_le 0).le)
          (le_trans hab_le (mul_le_mul_of_nonneg_right CA16_abundancy_le (stepRatio_pos (by decide) 1).le))
        have hsr8011 : stepRatio 8011 0 = (8012 : ℝ) / 8011 := by unfold stepRatio; norm_num
        have hsr127 : stepRatio 127 1 = ((127 : ℝ) ^ 3 - 1) / (127 * ((127 : ℝ) ^ 2 - 1)) := by
          unfold stepRatio; norm_num
        rw [hsr8011, hsr127] at hle16
        unfold scale at hle16
        norm_num at hle16
      · -- Subcase 2c: v_29 <= 2, v_127 <= 1, v_2 <= 16, v_3 <= 10, v_13 <= 4
        have h127le : k.factorization 127 ≤ 1 := by omega
        have hab_le : abundancy k * stepRatio 8011 0 ≤
            abundancy CA16 * (stepRatio 2 15 * stepRatio 3 9 * stepRatio 13 3) := by
          set P := (𝒩            8100).filter 𝒦        
          have h8011P : 8011 ∈ P := 𝒞.mpr                 ⟨𝒬.mpr                (by decide), hp8011⟩
          have h2P : 2 ∈ P.erase 8011 := 𝒥.mpr                ⟨by decide,
            𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩
          have h3P : 3 ∈ (P.erase 8011).erase 2 := 𝒥.mpr                ⟨by decide,
            𝒥.mpr                ⟨by decide,
              𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩⟩
          have h13P : 13 ∈ ((P.erase 8011).erase 2).erase 3 := 𝒥.mpr                ⟨by decide,
            𝒥.mpr                ⟨by decide,
              𝒥.mpr                ⟨by decide,
                𝒞.mpr                 ⟨𝒬.mpr                (by decide), by decide⟩⟩⟩⟩
          set P' := (((P.erase 8011).erase 2).erase 3).erase 13
          have hsplit : ∀ f : ℕ → ℝ,
              (∏ p ∈ P, f p) = f 8011 * (f 2 * (f 3 * (f 13 * ∏ p ∈ P', f p))) := by
            intro f
            rw [← 𝒯                     P f h8011P, ← 𝒯                     (P.erase 8011) f h2P,
                ← 𝒯                     ((P.erase 8011).erase 2) f h3P,
                ← 𝒯                     (((P.erase 8011).erase 2).erase 3) f h13P]
          rw [abundancy_eq_prod ha_pos P hk_pf (fun p hp => (𝒞.mp                 hp).2),
              CA16_abundancy, hsplit, hsplit]
          have hrest : ∏ p ∈ P', primeAbund p (k.factorization p) ≤
              ∏ p ∈ P', primeAbund p (c16 p) := by
            refine 𝒵                  
              (fun p hp => (primeAbund_pos (𝒞.mp                
                (𝒢                       (𝒢                      
                  (𝒢                       (𝒢                       hp))))).2.two_le _).le)
              (fun p hp => ?_)
            have hne13 : p ≠ 13 := (𝒥.mp                hp).1
            have hp1 := (𝒥.mp                hp).2
            have hne3 : p ≠ 3 := (𝒥.mp                hp1).1
            have hp2 := (𝒥.mp                hp1).2
            have hne2 : p ≠ 2 := (𝒥.mp                hp2).1
            have hp3 := (𝒥.mp                hp2).2
            have hpf := 𝒞.mp                 (𝒢                       hp3)
            refine primeAbund_mono hpf.2.two_le ?_
            by_cases hle8011 : p ≤ 8011
            · by_cases h29 : p = 29
              · subst h29; have : c16 29 = 2 := (by decide); omega
              · by_cases h127 : p = 127
                · subst h127; have : c16 127 = 1 := (by decide); omega
                · exact hub_other p hpf.2 hle8011 hne2 hne3 hne13 h29 h127
            · rw [hfac_ge_8011 p hpf.2 (by omega)]; exact 𝓁           _
          have h8011_eq : primeAbund 8011 (k.factorization 8011) * stepRatio 8011 0 =
              primeAbund 8011 (c16 8011) := by
            rw [hfac_8011, show c16 8011 = 1 by decide, ← primeAbund_succ hp8011.two_le]
          have h2_le : primeAbund 2 (k.factorization 2) ≤ primeAbund 2 (c16 2) * stepRatio 2 15 := by
            rw [show c16 2 = 15 by decide, ← primeAbund_succ (by decide)]
            exact primeAbund_mono (by decide) h2_ub
          have h3_le : primeAbund 3 (k.factorization 3) ≤ primeAbund 3 (c16 3) * stepRatio 3 9 := by
            rw [show c16 3 = 9 by decide, ← primeAbund_succ (by decide)]
            exact primeAbund_mono (by decide) h3_ub
          have h13_le : primeAbund 13 (k.factorization 13) ≤ primeAbund 13 (c16 13) * stepRatio 13 3 := by
            rw [show c16 13 = 3 by decide, ← primeAbund_succ (by decide)]
            exact primeAbund_mono (by decide) h13_ub
          have hrest_pos : 0 ≤ ∏ p ∈ P', primeAbund p (k.factorization p) :=
            𝓆                  fun p hp => (primeAbund_pos (𝒞.mp                
              (𝒢                       (𝒢                      
                (𝒢                       (𝒢                       hp))))).2.two_le _).le
          have hprod23 : primeAbund 2 (k.factorization 2) * primeAbund 3 (k.factorization 3) ≤
              (primeAbund 2 (c16 2) * stepRatio 2 15) * (primeAbund 3 (c16 3) * stepRatio 3 9) :=
            mul_le_mul h2_le h3_le (primeAbund_pos (by decide) _).le
              (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) _)).le
          have hprod2313 : (primeAbund 2 (k.factorization 2) * primeAbund 3 (k.factorization 3)) *
                primeAbund 13 (k.factorization 13) ≤
              ((primeAbund 2 (c16 2) * stepRatio 2 15) * (primeAbund 3 (c16 3) * stepRatio 3 9)) *
                (primeAbund 13 (c16 13) * stepRatio 13 3) :=
            mul_le_mul hprod23 h13_le (primeAbund_pos (by decide) _).le
              (mul_pos (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) _))
                (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) _))).le
          have hRHS_pos : 0 ≤ primeAbund 8011 (c16 8011) *
              (((primeAbund 2 (c16 2) * stepRatio 2 15) * (primeAbund 3 (c16 3) * stepRatio 3 9)) *
                (primeAbund 13 (c16 13) * stepRatio 13 3)) :=
            (mul_pos (primeAbund_pos hp8011.two_le _)
              (mul_pos (mul_pos (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) 15))
                (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) 9)))
                (mul_pos (primeAbund_pos (by decide) _) (stepRatio_pos (by decide) 3)))).le
          calc primeAbund 8011 (k.factorization 8011) * (primeAbund 2 (k.factorization 2) *
                (primeAbund 3 (k.factorization 3) * (primeAbund 13 (k.factorization 13) *
                  ∏ p ∈ P', primeAbund p (k.factorization p)))) * stepRatio 8011 0
              = (primeAbund 8011 (k.factorization 8011) * stepRatio 8011 0) *
                ((primeAbund 2 (k.factorization 2) * primeAbund 3 (k.factorization 3)) *
                  primeAbund 13 (k.factorization 13)) *
                ∏ p ∈ P', primeAbund p (k.factorization p) := by ring
            _ = primeAbund 8011 (c16 8011) *
                ((primeAbund 2 (k.factorization 2) * primeAbund 3 (k.factorization 3)) *
                  primeAbund 13 (k.factorization 13)) *
                ∏ p ∈ P', primeAbund p (k.factorization p) := by rw [h8011_eq]
            _ ≤ primeAbund 8011 (c16 8011) *
                (((primeAbund 2 (c16 2) * stepRatio 2 15) * (primeAbund 3 (c16 3) * stepRatio 3 9)) *
                  (primeAbund 13 (c16 13) * stepRatio 13 3)) *
                ∏ p ∈ P', primeAbund p (k.factorization p) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hprod2313 (primeAbund_pos hp8011.two_le _).le) hrest_pos
            _ ≤ primeAbund 8011 (c16 8011) *
                (((primeAbund 2 (c16 2) * stepRatio 2 15) * (primeAbund 3 (c16 3) * stepRatio 3 9)) *
                  (primeAbund 13 (c16 13) * stepRatio 13 3)) *
                ∏ p ∈ P', primeAbund p (c16 p) :=
                mul_le_mul_of_nonneg_left hrest hRHS_pos
            _ = primeAbund 8011 (c16 8011) * (primeAbund 2 (c16 2) * (primeAbund 3 (c16 3) *
                (primeAbund 13 (c16 13) * ∏ p ∈ P', primeAbund p (c16 p)))) *
                (stepRatio 2 15 * stepRatio 3 9 * stepRatio 13 3) := by ring
        have hpos_sr : 0 < stepRatio 2 15 * stepRatio 3 9 * stepRatio 13 3 :=
          mul_pos (mul_pos (stepRatio_pos (by decide) 15) (stepRatio_pos (by decide) 9))
            (stepRatio_pos (by decide) 3)
        have hle16 := le_trans (mul_le_mul_of_nonneg_right hab_ge (stepRatio_pos hp8011.two_le 0).le)
          (le_trans hab_le (mul_le_mul_of_nonneg_right CA16_abundancy_le hpos_sr.le))
        have hsr8011 : stepRatio 8011 0 = (8012 : ℝ) / 8011 := by unfold stepRatio; norm_num
        have hsr2 : stepRatio 2 15 = ((2 : ℝ) ^ 17 - 1) / (2 * ((2 : ℝ) ^ 16 - 1)) := by
          unfold stepRatio; norm_num
        have hsr3 : stepRatio 3 9 = ((3 : ℝ) ^ 11 - 1) / (3 * ((3 : ℝ) ^ 10 - 1)) := by
          unfold stepRatio; norm_num
        have hsr13 : stepRatio 13 3 = ((13 : ℝ) ^ 5 - 1) / (13 * ((13 : ℝ) ^ 4 - 1)) := by
          unfold stepRatio; norm_num
        rw [hsr8011, hsr2, hsr3, hsr13] at hle16
        unfold scale at hle16
        norm_num at hle16

/-- Main theorem: `a 15` does not divide `a 16` because `2^15 ∣ a 15` while `¬ (2^15 ∣ a 16)`. -/
theorem not_a15_dvd_a16 : ¬ (a 15 ∣ a 16) := fun hdvd =>
  not_two_pow_15_dvd_a16 (dvd_trans two_pow_15_dvd_a15 hdvd)

end OMA.P_oeis_a023199

theorem OMA.solution : type_of% @OMA.S_oeis_a023199.main :=
  OMA.P_oeis_a023199.not_a15_dvd_a16
