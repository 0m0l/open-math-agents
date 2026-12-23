import OMAStatements.S_oeis_a005528

/-!
# A cofactor reduction for the Størmer density conjecture

-- Credit: @teamwong111

A witness prime for k ≥ 2 is unique. Its complementary divisor d satisfies
2d ≤ k. In a residue class k = dm+r with d dividing r²+1, the quotient is
the quadratic polynomial d m² + 2r m + (r²+1)/d of discriminant −4.
This is the cofactor switch used in prime-value approaches to polynomial
smoothness. See Greg Martin, arXiv math/9909180.

H1 is a mean-value problem for explicit local factors. The number of root
classes is multiplied by the Bateman–Horn product over primes up to d.
For an odd prime dividing d the quotient polynomial is linear modulo that
prime. At 2 it takes only odd values if d is even. The other odd primes
have two roots when they split in the Gaussian integers and zero otherwise.

For a classical route to H1, write the weight as B(d) F(d)/(d log 2),
where B(d) is the product through d for the polynomial x²+1 itself.
The Dirichlet series of F factors as ζ(s) L(s,χ₄) G(s). With t = p^(−s),
the Euler factors of G are (1+2t)(1−t) at 2, (1−t)(1+pt/(p−2))
at split odd primes, and 1−t² at inert primes. The product is absolutely
convergent for Re(s)>1/2. Convolution gives F mean A = L(1,χ₄) G(1).
Cancellation of Euler factors gives B(d) → 1/A, so partial summation
yields H1. This argument is a guide to the arithmetic hypothesis.

H2 concerns the error in predicting the prime count for each cofactor.
For 2^j ≤ d < 2^(j+1) and 2^m ≤ N < 2^(m+1), the logarithm of N²/d is
represented by (2m−j) log 2. H2 asks for total absolute error o(N) over
these growing ranges. Estimates for each fixed polynomial alone do not supply it.

The model sums to the harmonic difference H_{2m}−H_m in the limit. The
proof treats arbitrary N and includes the exceptional Størmer number 1.
-/

namespace OMA.R_oeis_a005528_R3

open Filter OMA.S_oeis_a005528
open scoped Classical Topology BigOperators

/-- The dyadic harmonic mean of the local factors for the quotient polynomials. -/
def H1 : Prop :=
  let weight (d : ℕ) : ℝ :=
    let roots := ((Finset.range d).filter (fun r => d ∣ r^2+1)).card
    let localProduct : ℝ := ∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
      if p = 2 then (if 2 ∣ d then 2 else 1)
      else if p ∣ d then 1
      else if p % 4 = 1 then ((p : ℝ)-2)/(p-1) else (p : ℝ)/(p-1)
    roots * localProduct / ((d : ℝ) * Real.log 2)
  Tendsto (fun j : ℕ => ∑ d ∈ Finset.Ico (2^j) (2^(j+1)), weight d) atTop (𝓝 1)

/-- An averaged prime-value estimate for the family of all small cofactors. -/
def H2 : Prop :=
  let weight (d : ℕ) : ℝ :=
    let roots := ((Finset.range d).filter (fun r => d ∣ r^2+1)).card
    let localProduct : ℝ := ∏ p ∈ (Finset.Icc 2 d).filter Nat.Prime,
      if p = 2 then (if 2 ∣ d then 2 else 1)
      else if p ∣ d then 1
      else if p % 4 = 1 then ((p : ℝ)-2)/(p-1) else (p : ℝ)/(p-1)
    roots * localProduct / ((d : ℝ) * Real.log 2)
  let count (N d : ℕ) := ((Finset.range N).filter (fun k =>
    2*d ≤ k ∧ d ∣ k^2+1 ∧ ((k^2+1)/d).Prime)).card
  Tendsto (fun N : ℕ =>
    let m := Nat.log 2 N
    ∑ j ∈ Finset.range m, ∑ d ∈ Finset.Ico (2^j) (2^(j+1)),
      |(count N d : ℝ) / N - weight d / (2*m-j : ℕ)|) atTop (𝓝 0)

section

private theorem cofactor_size {k d p : ℕ} (hk : 2 ≤ k) (heq : p*d = k^2+1) :
    2*d ≤ k ↔ 2*k ≤ p := by
  constructor
  · intro hd
    by_contra! h
    have hd0 : 0 < d := by
      by_contra! hz
      obtain rfl : d = 0 := by omega
      simp at heq
    have h1 := Nat.mul_lt_mul_of_pos_right h hd0
    have h2 := Nat.mul_le_mul_left k hd
    nlinarith
  · intro hp
    by_contra! h
    have h1 := Nat.mul_le_mul_left k (show k+1 ≤ 2*d by omega)
    have h2 := Nat.mul_le_mul_right d hp
    nlinarith

private theorem unique_prime_over_twice {k p q : ℕ} (hk : 2 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hdp : p ∣ k^2+1) (hdq : q ∣ k^2+1)
    (hbp : 2*k ≤ p) (hbq : 2*k ≤ q) : p = q := by
  by_contra h
  have hprod := ((Nat.coprime_primes hp hq).mpr h).mul_dvd_of_dvd_of_dvd hdp hdq
  have hle := Nat.le_of_dvd (by positivity : 0 < k^2+1) hprod
  nlinarith [Nat.mul_le_mul hbp hbq, Nat.mul_le_mul hk hk]

theorem cofactor_count (N : ℕ) :
    Nat.count IsTerm N = (if 1 < N then 1 else 0) +
      ∑ d ∈ Finset.range N, ((Finset.range N).filter (fun k =>
        2*d ≤ k ∧ d ∣ k^2+1 ∧ ((k^2+1)/d).Prime)).card := by
  classical
  let F (d k : ℕ) : Prop := 2*d ≤ k ∧ d ∣ k^2+1 ∧ ((k^2+1)/d).Prime
  change Nat.count IsTerm N = _ +
    ∑ d ∈ Finset.range N, ((Finset.range N).filter (F d)).card
  have of_mem {k d : ℕ} (hd : F d k) : 2 ≤ k ∧ IsTerm k := by
    obtain ⟨hsize, hdvd, hprime⟩ := hd
    have hdpos : 0 < d := by
      by_contra! h
      obtain rfl : d = 0 := by omega
      simp at hdvd
    have hk : 2 ≤ k := by omega
    have hprod := Nat.div_mul_cancel hdvd
    refine ⟨hk, by omega, (k^2+1)/d, hprime, ⟨d,hprod.symm⟩, ?_⟩
    exact (cofactor_size hk hprod).mp hsize
  have one_per_term {k : ℕ} (hkN : k < N) (hk : 2 ≤ k) (ht : IsTerm k) :
      ((Finset.range N).filter (fun d => F d k)).card = 1 := by
    obtain ⟨_, p, hp, hdvd, hsize⟩ := ht
    obtain ⟨d, hprod⟩ := hdvd
    have hdp : 0 < d := by
      by_contra! hz
      have : d = 0 := by omega
      simp [this] at hprod
    have hdsize := (cofactor_size hk hprod.symm).mpr hsize
    have hquot : (k^2+1)/d = p := by simp [hprod, hdp.ne']
    apply Finset.card_eq_one_iff_existsUnique.mpr
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hdsize, ⟨p, by simpa [Nat.mul_comm] using hprod⟩, hquot ▸ hp⟩, ?_⟩
    intro e he
    obtain ⟨heSize, hed, hePrime⟩ := (Finset.mem_filter.mp he).2
    have heprod := Nat.div_mul_cancel hed
    have hq := unique_prime_over_twice hk hePrime hp
      (show (k^2+1)/e ∣ k^2+1 from ⟨e, heprod.symm⟩) ⟨d, hprod⟩
      ((cofactor_size hk heprod).mp heSize) hsize
    rw [hq, hprod] at heprod
    exact Nat.eq_of_mul_eq_mul_left hp.pos heprod
  have point (k : ℕ) (hkN : k ∈ Finset.range N) :
      (if IsTerm k then 1 else 0 : ℕ) =
        (if k = 1 then 1 else 0) + ((Finset.range N).filter (fun d => F d k)).card := by
    by_cases hspec : 2 ≤ k ∧ IsTerm k
    · have hne : k ≠ 1 := by omega
      simp [hspec.2, hne, one_per_term (Finset.mem_range.mp hkN) hspec.1 hspec.2]
    · have hempty : (Finset.range N).filter (fun d => F d k) = ∅ :=
        Finset.filter_false_of_mem fun d _ h => hspec (of_mem h)
      rw [hempty, Finset.card_empty, Nat.add_zero]
      by_cases hone : k = 1
      · subst k
        have ht : IsTerm 1 := ⟨by decide, 2, by decide, by decide, by decide⟩
        simp [ht]
      · have ht : ¬ IsTerm k := fun ht => hspec ⟨by have := ht.1; omega, ht⟩
        simp [hone, ht]
  rw [Nat.count_eq_card_filter_range, Finset.card_filter, Finset.sum_congr rfl point,
    Finset.sum_add_distrib]
  congr 1
  · simp
  · simp_rw [Finset.card_filter]
    exact Finset.sum_comm

theorem cofactor_count_dyadic (N : ℕ) :
    Nat.count IsTerm N = (if 1 < N then 1 else 0) +
      ∑ j ∈ Finset.range (Nat.log 2 N), ∑ d ∈ Finset.Ico (2^j) (2^(j+1)),
        ((Finset.range N).filter (fun k =>
          2*d ≤ k ∧ d ∣ k^2+1 ∧ ((k^2+1)/d).Prime)).card := by
  classical
  rw [cofactor_count]
  congr 1
  by_cases hn : N = 0
  · subst N
    simp
  let Q (d : ℕ) := ((Finset.range N).filter (fun k =>
    2*d ≤ k ∧ d ∣ k^2+1 ∧ ((k^2+1)/d).Prime)).card
  change ∑ d ∈ Finset.range N, Q d =
    ∑ j ∈ Finset.range (Nat.log 2 N), ∑ d ∈ Finset.Ico (2^j) (2^(j+1)), Q d
  have bins (m : ℕ) : (∑ j ∈ Finset.range m, ∑ d ∈ Finset.Ico (2^j) (2^(j+1)), Q d) =
      ∑ d ∈ Finset.Ico 1 (2^m), Q d := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      apply Finset.sum_Ico_consecutive
      · exact Nat.one_le_two_pow
      · rw [pow_succ]
        omega
  rw [bins]
  have qzero : Q 0 = 0 := by simp [Q]
  let b := 2 ^ Nat.log 2 N
  have hb : N < b*2 := by
    simpa [b, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have tail : (∑ d ∈ Finset.Ico b N, Q d) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hbd := (Finset.mem_Ico.mp hd).1
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k hk h
    have := Finset.mem_range.mp hk
    obtain ⟨hsize, _⟩ := h
    omega
  calc
    _ = ∑ d ∈ Finset.range b, Q d := by
      simpa only [tail, Nat.add_zero] using
        (Finset.sum_range_add_sum_Ico Q (show b ≤ N from Nat.pow_log_le_self 2 hn)).symm
    _ = ∑ d ∈ Finset.Ico 1 b, Q d := by
      simpa [qzero] using
        (Finset.sum_range_add_sum_Ico Q (show 1 ≤ b from Nat.one_le_two_pow)).symm

private lemma reciprocal_block (m : ℕ) :
    (∑ j ∈ Finset.range m, (1 : ℝ) / (2*m-j : ℕ)) =
      (harmonic (2*m) : ℝ) - (harmonic m : ℝ) := by
  have reverse := Finset.sum_range_reflect (fun i : ℕ => (1 : ℝ) / (m+i+1 : ℕ)) m
  have eqrev : (∑ j ∈ Finset.range m, (1 : ℝ) / (2*m-j : ℕ)) =
      ∑ j ∈ Finset.range m, (1 : ℝ) / (m+(m-1-j)+1 : ℕ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show 2*m-j = m+(m-1-j)+1 by omega]
  rw [eqrev, reverse, two_mul, harmonic, Finset.sum_range_add]
  simp [harmonic, one_div]

private lemma reciprocal_block_limit :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, (1 : ℝ) / (2*m-j : ℕ))
      atTop (𝓝 (Real.log 2)) := by
  have hdouble : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 2*m; omega) tendsto_id
  have h := ((Real.tendsto_harmonic_sub_log.comp hdouble).sub Real.tendsto_harmonic_sub_log).add
    (tendsto_const_nhds (x := Real.log 2))
  simp only [sub_self, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  rw [reciprocal_block]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm']
  ring

theorem dyadic_model_limit (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, v j / (2*m-j : ℕ))
      atTop (𝓝 (Real.log 2)) := by
  have havg : Tendsto (fun m : ℕ => (m:ℝ)⁻¹ * ∑ j ∈ Finset.range m, |v j - 1|)
      atTop (𝓝 0) := by
    have hz : Tendsto (fun j => |v j - 1|) atTop (𝓝 0) := by
      simpa using (hv.sub (tendsto_const_nhds (x := (1:ℝ)))).abs
    exact hz.cesaro
  have herr : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, (v j-1) / (2*m-j : ℕ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ havg
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    rw [Real.norm_eq_abs, mul_comm (m : ℝ)⁻¹, ← div_eq_mul_inv, Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (2*m-j) : 0 ≤ ((2*m-j:ℕ):ℝ))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast (show 0 < m by omega))
      (by exact_mod_cast (show m ≤ 2*m-j by omega))
  have h := herr.add reciprocal_block_limit
  simp only [zero_add] at h
  apply h.congr
  intro m
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_div, sub_add_cancel]

lemma nth_of_count_density (p : ℕ → Prop) [DecidablePred p] (L : ℝ) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (nhds L)) :
    Tendsto (fun n : ℕ => (Nat.nth p (n - 1) : ℝ) / n) atTop (nhds (1 / L)) := by
  have hinf : (Set.ofPred p).Infinite := by
    intro hf
    apply hL.ne'
    apply tendsto_nhds_unique h
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (hf.toFinset.card : ℝ))
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hf n) (Nat.cast_nonneg _)
  have hsub := h.comp (Nat.nth_strictMono hinf).tendsto_atTop
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / Nat.nth p n) atTop (nhds L) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite hinf] using hsub
  have hinv : Tendsto (fun n : ℕ => (Nat.nth p n : ℝ) / n) atTop (nhds (1 / L)) := by
    simpa only [one_div, inv_div] using hratio.inv₀ hL.ne'
  apply (tendsto_add_atTop_iff_nat 1).1
  have hmul := hinv.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  simp [Nat.cast_ne_zero.mpr hn, div_mul_div_cancel₀]

private theorem count_density_of_cofactors (weight : ℕ → ℝ)
    (localMean : Tendsto (fun j : ℕ => ∑ d ∈ Finset.Ico (2^j) (2^(j+1)), weight d)
      atTop (𝓝 1))
    (primeError : let count (N d : ℕ) := ((Finset.range N).filter (fun k =>
        2*d ≤ k ∧ d ∣ k^2+1 ∧ ((k^2+1)/d).Prime)).card
      Tendsto (fun N : ℕ =>
        let m := Nat.log 2 N
        ∑ j ∈ Finset.range m, ∑ d ∈ Finset.Ico (2^j) (2^(j+1)),
          |(count N d : ℝ) / N - weight d / (2*m-j : ℕ)|) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (Nat.count IsTerm N : ℝ) / N) atTop (𝓝 (Real.log 2)) := by
  let bins (j : ℕ) := Finset.Ico (2^j) (2^(j+1))
  let m (N : ℕ) := Nat.log 2 N
  let count (N d : ℕ) := ((Finset.range N).filter (fun k =>
    2*d ≤ k ∧ d ∣ k^2+1 ∧ ((k^2+1)/d).Prime)).card
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2^b : ℕ)] with N hN
    exact Nat.le_log_of_pow_le (by decide) hN
  let actual (N : ℕ) := ∑ j ∈ Finset.range (m N), ∑ d ∈ bins j, (count N d : ℝ) / N
  let model (N : ℕ) := ∑ j ∈ Finset.range (m N), (∑ d ∈ bins j, weight d) / (2*m N-j : ℕ)
  have hmodel : Tendsto model atTop (𝓝 (Real.log 2)) := (dyadic_model_limit _ localMean).comp hm
  have hdiff : Tendsto (fun N => actual N - model N) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ primeError
    filter_upwards with N
    dsimp only [actual, model]
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hactual : Tendsto actual atTop (𝓝 (Real.log 2)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hmodel
  have htotal := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add hactual
  rw [zero_add] at htotal
  apply htotal.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  dsimp only [actual]
  rw [cofactor_count_dyadic, if_pos (by omega : 1 < N)]
  push_cast
  simp only [add_div, Finset.sum_div, bins, m, count]

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005528.main := by
  intro localMean primeError
  exact nth_of_count_density IsTerm (Real.log 2) (Real.log_pos (by norm_num))
    (count_density_of_cofactors _ localMean primeError)

end OMA.R_oeis_a005528_R3
