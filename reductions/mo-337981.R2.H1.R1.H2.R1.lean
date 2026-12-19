import OMAReductions.R_mo_337981_R2_H1_R1

/-!
# Necessary arithmetic conditions for a composite divisor-variance collision
For t(n) the divisor count and M(n) the unnormalized variance numerator,
let g(n) = gcd(n, |M(n)|). A collision forces n/g(n) to divide the square of
the other divisor count. If m/g(m)=u*a² and n/g(n)=v*b² with u,v squarefree,
then 35*u*v ≤ 384*g(m)*g(n). In particular u*v ≤ 10 when both gcds are one.
The two residual questions separate pairs containing a squarefree integer from
pairs in which both integers have repeated prime factors.
-/

/-
Credit to @SaveEnergy. The moment identity, endpoint estimates and
 the argument for 2n < m τ(n) are adapted from @thehalvo's root desk notes.
The parent reduction is by @rickyrobinett.
-/
namespace DivisorVarianceBounds

open Finset OMA.S_mo_337981

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L25-L104 (via LTS Wiki)
private def factor (p : ℕ) (u : ℚ) (n : ℕ) := if p ∣ n then u else 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L26-L27 (via LTS Wiki)
private def weight (n : ℕ) : ℚ :=
  factor 2 8 n * factor 3 3 n * factor 5 (8/5) n * factor 7 (8/7) n

private lemma factor_mul {p a b : ℕ} (u : ℚ) (hp : p.Prime) (hc : a.Coprime b) :
    factor p u (a*b) = factor p u a * factor p u b := by
  have hn : ¬ (p ∣ a ∧ p ∣ b) := by
    rintro ⟨ha,hb⟩
    have := Nat.dvd_gcd ha hb
    rw [hc.gcd_eq_one] at this
    exact hp.not_dvd_one this
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ b <;> simp_all [factor, hp.dvd_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L38-L43 (via LTS Wiki)
private lemma weight_mul {a b : ℕ} (hc : a.Coprime b) :
    weight (a*b) = weight a * weight b := by
  unfold weight
  rw [factor_mul 8 (by decide) hc, factor_mul 3 (by decide) hc,
    factor_mul (8/5) (by decide) hc, factor_mul (8/7) (by decide) hc]
  ring

private lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight factor
  positivity

private lemma local_bound {p : ℕ} (hp : 2 ≤ p) {C : ℚ} (hC : 0 ≤ C)
    (base : ∀ i ≤ 3, ((i:ℕ)+1 : ℚ)^3 ≤ C * (p:ℚ)^i) (e : ℕ) :
    ((e:ℚ)+1)^3 ≤ C * (p:ℚ)^e := by
  induction e with
  | zero => exact base 0 (by decide)
  | succ e ih =>
    by_cases h : e < 3
    · exact base (e+1) (by omega)
    have h3 : 3 ≤ (e:ℚ) := by exact_mod_cast (show 3 ≤ e by omega)
    have h₁ : ((e:ℚ)+2)^3 ≤ 2*((e:ℚ)+1)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg ((e:ℚ)+2)),
        sq_nonneg ((e:ℚ)-3), mul_nonneg (sub_nonneg.mpr h3) (show (0:ℚ) ≤ e by positivity)]
    have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_succ, pow_succ (p:ℚ)]
    nlinarith only [h₁, mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℚ) ≤ 2),
      mul_le_mul_of_nonneg_right hp' (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg p) e))]

private lemma factor_pow {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (u : ℚ) (e : ℕ) :
    factor r u (p^(e+1)) = if r = p then u else 1 := by
  have h : r ∣ p^(e+1) ↔ r = p := by
    constructor
    · intro hd
      exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
    · rintro rfl
      exact dvd_pow_self _ (by omega)
  simp [factor,h]

private lemma prime_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (((p^e).divisors.card : ℕ) : ℚ)^3 ≤ weight (p^e) * (p:ℚ)^e := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.cast_add, Nat.cast_one]
  cases e with
  | zero => norm_num [weight, factor]
  | succ e =>
    unfold weight
    rw [factor_pow (by decide) hp, factor_pow (by decide) hp,
      factor_pow (by decide) hp, factor_pow (by decide) hp]
    by_cases hb : p < 8
    · interval_cases p <;> first | (exfalso; exact (by decide : ¬Nat.Prime _) hp) | (apply local_bound (by decide) (by norm_num); intro i hi; interval_cases i <;> norm_num)
    · have hp8 : (8:ℚ) ≤ p := by exact_mod_cast (show 8 ≤ p by omega)
      simp only [if_neg (show 2 ≠ p by omega), if_neg (show 3 ≠ p by omega),
        if_neg (show 5 ≠ p by omega), if_neg (show 7 ≠ p by omega), one_mul]
      have h := local_bound (p:=8) (C:=1) (by decide) (by decide)
        (by intro i hi; interval_cases i <;> norm_num) (e+1)
      exact (by simpa only [one_mul, Nat.cast_ofNat] using h : ((↑(e+1) : ℚ)+1)^3 ≤ (8:ℚ)^(e+1)).trans (pow_le_pow_left₀ (by norm_num) hp8 _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L94-L103 (via LTS Wiki)
theorem divisor_cube (n : ℕ) : (n.divisors.card : ℚ)^3 ≤ weight n * n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp => simpa only [Nat.cast_pow] using prime_bound hp e
  | coprime a b _ _ hc ha hb =>
    rw [hc.card_divisors_mul, Nat.cast_mul, mul_pow, weight_mul hc, Nat.cast_mul]
    calc
      _ ≤ (weight a * a) * (weight b * b) := mul_le_mul ha hb (by positivity)
        (mul_nonneg (weight_pos a).le (Nat.cast_nonneg _))
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L105-L117 (via LTS Wiki)
theorem cube_global (n : ℕ) : 35*n.divisors.card^3 ≤ 1536*n := by
  have h := divisor_cube n
  have f (p : ℕ) (u : ℚ) (hu : 1 ≤ u) : factor p u n ≤ u := by
    unfold factor
    split <;> first | exact le_rfl | exact hu
  have hf (p : ℕ) (u : ℚ) (hu : 0 ≤ u) : 0 ≤ factor p u n := by
    unfold factor
    split <;> positivity
  have hw : weight n ≤ 8*3*(8/5)*(8/7) := by
    unfold weight
    gcongr <;> first | apply f; norm_num | positivity | apply hf; norm_num
  have h' := h.trans (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg n))
  exact_mod_cast (show (35:ℚ)*(n.divisors.card : ℚ)^3 ≤ 1536*n by linarith)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L140-L142 (via LTS Wiki)
private theorem count_pos {n : ℕ} (hn : 0 < n) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L143-L155 (via LTS Wiki)
theorem endpoint_bound {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1)^2 ≤ 2 * n.divisors.card * divisorVariance n := by
  let μ : ℚ := (∑ d ∈ n.divisors, (d : ℚ)) / n.divisors.card
  have hne : n ≠ 1 := by omega
  have hpair : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, show n ≠ 0 by omega]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => ((d : ℚ) - μ)^2)
    hpair (fun i _ _ => sq_nonneg _)
  rw [Finset.sum_insert (by simpa using Ne.symm hne), Finset.sum_singleton, Nat.cast_one] at h
  have hc : (n.divisors.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos (by omega : 0 < n)).ne'
  change _ ≤ 2 * (n.divisors.card : ℚ) * ((∑ d ∈ n.divisors, ((d : ℚ) - μ)^2) / n.divisors.card)
  rw [mul_assoc, mul_div_cancel₀ _ hc]
  nlinarith [sq_nonneg ((n : ℚ) + 1 - 2 * μ)]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L157-L172 (via LTS Wiki)
theorem moment {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℚ)^2 * divisorVariance n =
      n.divisors.card * (↑(∑ d ∈ n.divisors, d^2) : ℚ) - (↑(∑ d ∈ n.divisors, d) : ℚ)^2 := by
  let μ : ℚ := (∑ d ∈ n.divisors, (d : ℚ)) / n.divisors.card
  let D := n.divisors
  have hc : (D.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos hn).ne'
  change (D.card : ℚ)^2 * ((∑ d ∈ D, ((d : ℚ) - μ)^2) / D.card) = _
  have hex (x : ℚ) : (x - μ)^2 = x^2 - x*(2*μ) + μ^2 := by ring
  simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_const, nsmul_eq_mul]
  push_cast
  dsimp only [μ]
  change _ = (D.card : ℚ) * (∑ d ∈ D, (d : ℚ)^2) - (∑ d ∈ D, (d : ℚ))^2
  dsimp only [D] at *
  field_simp
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L174-L193 (via LTS Wiki)
theorem variance_upper {m : ℕ} (hm : 2 ≤ m) :
    4 * divisorVariance m ≤ ((m : ℚ)-1)^2 := by
  let t : ℚ := m.divisors.card
  let b : ℚ := ∑ d ∈ m.divisors, (d:ℚ)^2
  let s : ℚ := ∑ d ∈ m.divisors, (d:ℚ)
  have hsum := Finset.sum_le_sum (s := m.divisors) (f := fun d : ℕ => (d:ℚ)^2 + m)
    (g := fun d : ℕ => ((m:ℚ)+1)*d) (by
      intro d hd
      have hd1 : 1 ≤ (d:ℚ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have hdm : (d:ℚ) ≤ m := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < m) (Nat.dvd_of_mem_divisors hd)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hdm)])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  change b + t*m ≤ ((m:ℚ)+1)*s at hsum
  have he := moment (by omega : 0 < m)
  push_cast at he
  change t^2*divisorVariance m = t*b - s^2 at he
  have ht : 0 < t := by dsimp [t]; exact_mod_cast count_pos (by omega : 0 < m)
  apply le_of_mul_le_mul_left (a := t^2) _ (sq_pos_of_pos ht)
  nlinarith only [he, mul_le_mul_of_nonneg_left hsum ht.le,
    sq_nonneg (t*((m:ℚ)+1)-2*s)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L195-L218 (via LTS Wiki)
private theorem collision_size {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hc : (m:ℚ)*divisorVariance n = (n:ℚ)*divisorVariance m) :
    2*n < m*n.divisors.card := by
  have hup := variance_upper hm
  have hlo := endpoint_bound (by omega : 2 ≤ n)
  let t : ℚ := n.divisors.card
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hmn' : (m:ℚ) < n := by exact_mod_cast hmn
  have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
  have h : 2*(m:ℚ)*((n:ℚ)-1)^2 ≤ t*n*((m:ℚ)-1)^2 := calc
    _ ≤ 2*(m:ℚ)*(2*t*divisorVariance n) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    _ = t*n*(4*divisorVariance m) := by linear_combination 4*t*hc
    _ ≤ _ := mul_le_mul_of_nonneg_left hup (mul_nonneg ht (Nat.cast_nonneg _))
  have hl : 2*n < m*n.divisors.card := by
    by_contra! hx
    have hx' : (m:ℚ)*t ≤ 2*n := by dsimp [t]; exact_mod_cast hx
    have hs : ((m:ℚ)*((n:ℚ)-1))^2 ≤ ((n:ℚ)*((m:ℚ)-1))^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℚ)),
        mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ (n:ℚ)*((m:ℚ)-1)^2)]
    have hp := (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ (n:ℚ)-1))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ (m:ℚ)-1))).1 hs
    linarith
  exact hl

/-- Equal normalized divisor variances bound the divisor count of either input
in terms of the other one. -/
theorem collision_count_sq_lt22 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : (m : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance m) :
    n.divisors.card ^ 2 < 22 * m := by
  let t := n.divisors.card
  change t ^ 2 < 22 * m
  have hcube : 35 * t ^ 3 ≤ 1536 * n := cube_global n
  by_cases hmn : m < n
  · have hsize : 2 * n < m * t := collision_size hm hmn h
    rw [show t ^ 3 = t ^ 2 * t by ring] at hcube
    have hproduct : 35 * (t ^ 2 * t) < 768 * (m * t) := by omega
    simp only [← Nat.mul_assoc] at hproduct
    have hsmall : 35 * t ^ 2 < 768 * m := Nat.lt_of_mul_lt_mul_right hproduct
    omega
  · have hpair : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      simp [Finset.insert_subset_iff, Nat.mem_divisors, show n ≠ 0 by omega]
    have ht : 2 ≤ t := by
      have hcard : ({1, n} : Finset ℕ).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [show 1 ≠ n by omega])]
        simp
      simpa only [hcard] using Finset.card_le_card hpair
    have hstep : 2 * t ^ 2 ≤ t ^ 3 := by
      calc
        2 * t ^ 2 = t ^ 2 * 2 := Nat.mul_comm _ _
        _ ≤ t ^ 2 * t := Nat.mul_le_mul_left _ ht
        _ = t ^ 3 := by ring
    have hcube' : 35 * t ^ 3 ≤ 1536 * m :=
      hcube.trans (Nat.mul_le_mul_left _ (Nat.le_of_not_gt hmn))
    omega

/-- The small prime factors of `n` refine the collision bound. -/
theorem collision_count_sq_weighted {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : (m : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance m) :
    2 * (n.divisors.card : ℚ)^2 ≤ weight n * m := by
  let t : ℚ := n.divisors.card
  change 2 * t^2 ≤ weight n * m
  have hcube : t^3 ≤ weight n * n := divisor_cube n
  by_cases hmn : m < n
  · have ht : 0 < t := by
      dsimp [t]
      exact_mod_cast count_pos (by omega : 0 < n)
    have hsize : 2 * (n : ℚ) < (m : ℚ) * t := by
      dsimp [t]
      exact_mod_cast collision_size hm hmn h
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith only [hcube, mul_le_mul_of_nonneg_left hsize.le (weight_pos n).le]
  · have hpair : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      simp [Finset.insert_subset_iff, Nat.mem_divisors, show n ≠ 0 by omega]
    have hcount : 2 ≤ n.divisors.card := by
      have hcard : ({1, n} : Finset ℕ).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [show 1 ≠ n by omega])]
        simp
      simpa only [hcard] using Finset.card_le_card hpair
    have ht : 2 ≤ t := by dsimp [t]; exact_mod_cast hcount
    have hn' : (n : ℚ) ≤ m := by exact_mod_cast Nat.le_of_not_gt hmn
    nlinarith only [hcube, mul_le_mul_of_nonneg_left ht (sq_nonneg t),
      mul_le_mul_of_nonneg_left hn' (weight_pos n).le]

/-- Coprime inputs cannot both use the same small prime to increase their weight. -/
theorem weight_pair_le {m n : ℕ} (h : m.Coprime n) :
    weight m * weight n ≤ (1536 : ℚ) / 35 := by
  rw [← weight_mul h]
  unfold weight factor
  split_ifs <;> norm_num

end DivisorVarianceBounds

namespace OMA.S_mo_337981

open Finset

private theorem count_pos {n : ℕ} (hn : 0 < n) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L157-L172 (via LTS Wiki)
theorem moment {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℚ)^2 * divisorVariance n =
      n.divisors.card * (↑(∑ d ∈ n.divisors, d^2) : ℚ) - (↑(∑ d ∈ n.divisors, d) : ℚ)^2 := by
  let μ : ℚ := (∑ d ∈ n.divisors, (d : ℚ)) / n.divisors.card
  let D := n.divisors
  have hc : (D.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos hn).ne'
  change (D.card : ℚ)^2 * ((∑ d ∈ D, ((d : ℚ) - μ)^2) / D.card) = _
  have hex (x : ℚ) : (x - μ)^2 = x^2 - x*(2*μ) + μ^2 := by ring
  simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_const, nsmul_eq_mul]
  push_cast
  dsimp only [μ]
  change _ = (D.card : ℚ) * (∑ d ∈ D, (d : ℚ)^2) - (∑ d ∈ D, (d : ℚ))^2
  dsimp only [D] at *
  field_simp
  ring

private def integralDivisorMoment (n : ℕ) : ℤ :=
  (n.divisors.card : ℤ) * (↑(∑ d ∈ n.divisors, d^2) : ℤ) -
    (↑(∑ d ∈ n.divisors, d) : ℤ)^2

theorem dvd_moment_mul_divisor_card_sq_of_equal_scaled_variance
    (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hcop : m.Coprime n)
    (heq : (m : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance m) :
    m ∣ (integralDivisorMoment m).natAbs * n.divisors.card ^ 2 := by
  have hmoment (k : ℕ) (hk : 0 < k) :
      (k.divisors.card : ℚ)^2 * divisorVariance k = ((integralDivisorMoment k : ℤ) : ℚ) := by
    unfold integralDivisorMoment
    push_cast
    simpa only [Nat.cast_sum, Nat.cast_pow] using moment hk
  have hmq := hmoment m (by omega)
  have hnq := hmoment n (by omega)
  have heqq : (m : ℚ) * (m.divisors.card : ℚ)^2 * (integralDivisorMoment n : ℚ) =
      (n : ℚ) * (n.divisors.card : ℚ)^2 * (integralDivisorMoment m : ℚ) := by
    rw [← hmq, ← hnq]
    calc
      _ = (m.divisors.card : ℚ)^2 * (n.divisors.card : ℚ)^2 * ((m : ℚ) * divisorVariance n) := by ring
      _ = _ := by rw [heq]; ring
  have heqz : (m : ℤ) * (m.divisors.card : ℤ)^2 * integralDivisorMoment n =
      (n : ℤ) * (n.divisors.card : ℤ)^2 * integralDivisorMoment m := by exact_mod_cast heqq
  have hdvdz : (m : ℤ) ∣ (n : ℤ) * (n.divisors.card : ℤ)^2 * integralDivisorMoment m := by
    rw [← heqz]
    exact ⟨(m.divisors.card : ℤ)^2 * integralDivisorMoment n, by ring⟩
  have hdvd : m ∣ n * n.divisors.card^2 * (integralDivisorMoment m).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
      (Int.natAbs_dvd_natAbs.mpr hdvdz)
  rw [mul_assoc] at hdvd
  simpa only [mul_comm] using hcop.dvd_of_dvd_mul_left hdvd

theorem div_gcd_moment_dvd_divisor_card_sq (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : m.Coprime n) (heq : (m : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance m) :
    m / m.gcd (integralDivisorMoment m).natAbs ∣ n.divisors.card ^ 2 := by
  let M := (integralDivisorMoment m).natAbs
  let g := m.gcd M
  change m / g ∣ n.divisors.card ^ 2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left M (by omega)
  have hm' : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m M)
  have hM' : g * (M / g) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right m M)
  have hdvd : g * (m / g) ∣ g * (M / g * n.divisors.card ^ 2) := by
    rw [← mul_assoc, hm', hM']
    exact dvd_moment_mul_divisor_card_sq_of_equal_scaled_variance m n hm hn hcop heq
  exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left hg.ne').mp hdvd)

theorem divisor_card_sq_dvd_of_coprime_moment (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : m.Coprime n) (hmom : m.Coprime (integralDivisorMoment m).natAbs)
    (heq : (m : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance m) :
    m ∣ n.divisors.card ^ 2 := by
  simpa only [hmom.gcd_eq_one, Nat.div_one] using
    div_gcd_moment_dvd_divisor_card_sq m n hm hn hcop heq

theorem sq_ge_mul_of_squarefree_part_dvd {m u v t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hu : Squarefree u) (he : m = u * v^2) (hdvd : m ∣ t^2) : u * m ≤ t^2 := by
  have hv : v ≠ 0 := by
    intro h
    simp [he, h] at hm
  have hvd : v^2 ∣ m := ⟨u, by simpa only [mul_comm] using he⟩
  have hvt : v ∣ t :=
    (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hvd.trans hdvd)
  obtain ⟨w, rfl⟩ := hvt
  rw [he, mul_pow, mul_comm u] at hdvd
  have huw : u ∣ w := (hu.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp
    ((mul_dvd_mul_iff_left (pow_ne_zero 2 hv)).mp hdvd)
  have hle : u ≤ w := Nat.le_of_dvd (Nat.pos_of_mul_pos_left ht) huw
  calc
    u * m = (v * u)^2 := by rw [he]; ring
    _ ≤ (v * w)^2 := by gcongr

theorem no_equal_scaled_variance_of_large_moment_reduced_squarefree_part
    {m n u v cutoff : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hcop : m.Coprime n)
    (hu : Squarefree u)
    (he : m / m.gcd (integralDivisorMoment m).natAbs = u * v^2)
    (hcut : cutoff * m.gcd (integralDivisorMoment m).natAbs ≤ u)
    (hbound : (m : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance m →
      n.divisors.card^2 < cutoff * m) :
    (m : ℚ) * divisorVariance n ≠ (n : ℚ) * divisorVariance m := by
  intro heq
  let M := (integralDivisorMoment m).natAbs
  let g := m.gcd M
  have hgm : g ∣ m := Nat.gcd_dvd_left m M
  have hg : 0 < g := Nat.gcd_pos_of_pos_left M (by omega)
  have hq : 0 < m / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgm) hg
  have hcount : 0 < n.divisors.card := count_pos (by omega)
  have hdvd : m / g ∣ n.divisors.card^2 :=
    div_gcd_moment_dvd_divisor_card_sq m n hm hn hcop heq
  have hge := sq_ge_mul_of_squarefree_part_dvd hq hcount hu he hdvd
  have hlarge : cutoff * m ≤ u * (m / g) := by
    calc
      cutoff * m = (cutoff * g) * (m / g) := by
        rw [mul_assoc, Nat.mul_div_cancel' hgm]
      _ ≤ _ := Nat.mul_le_mul_right _ hcut
  exact (not_le_of_gt (hbound heq)) (hlarge.trans hge)

end OMA.S_mo_337981

namespace OMA.S_mo_337981

open ArithmeticFunction

private theorem divisorMoment_prime_mul {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    integralDivisorMoment (p * q) =
      4 * (1 + (p : ℤ)^2) * (1 + (q : ℤ)^2) - ((1 + (p : ℤ)) * (1 + (q : ℤ)))^2 := by
  have hcp := (Nat.coprime_primes hp hq).mpr hpq
  rw [integralDivisorMoment, hcp.card_divisors_mul, hcp.sum_divisors_mul,
    ← sigma_apply, isMultiplicative_sigma.map_mul_of_coprime hcp, sigma_apply, sigma_apply]
  rw [hp.divisors, hq.divisors]
  simp [hp.ne_one.symm, hq.ne_one.symm]
  ring

private theorem not_dvd_moment_prime_mul {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hmod : p % 8 = 5 ∨ p % 8 = 7) :
    ¬ p ∣ (integralDivisorMoment (p*q)).natAbs := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpge : 5 ≤ p := by omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hd)
  intro hd
  have hz : (integralDivisorMoment (p*q) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  rw [divisorMoment_prime_mul hp hq hpq] at hz
  push_cast at hz
  have hpoly : 3 * (q : ZMod p)^2 - 2 * (q : ZMod p) + 3 = 0 := by
    simp at hz
    linear_combination hz
  have hs : IsSquare (-2 : ZMod p) := by
    refine ⟨(3 * (q : ZMod p) - 1) / 2, ?_⟩
    field_simp [htwo]
    linear_combination -3 * hpoly
  have hh := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hs
  omega

/-- The integral divisor moment is coprime to the product of two distinct
primes when each prime is congruent to 5 or 7 modulo 8. -/
theorem coprime_integralDivisorMoment_prime_mul {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) (hq8 : q % 8 = 5 ∨ q % 8 = 7) :
    (p*q).Coprime (integralDivisorMoment (p*q)).natAbs := by
  apply Nat.Coprime.mul_left
  · exact hp.coprime_iff_not_dvd.mpr (not_dvd_moment_prime_mul hp hq hpq hp8)
  · apply hq.coprime_iff_not_dvd.mpr
    simpa only [Nat.mul_comm q p] using not_dvd_moment_prime_mul hq hp hpq.symm hq8

end OMA.S_mo_337981

namespace OMA.S_mo_337981

/-- Every fixed size bound is exceeded by a composite whose scaled divisor
variance cannot agree with that of any coprime integer at least two. -/
theorem exists_gt_composite_variance_isolated
    (hbound : ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → m.Coprime n → Squarefree m →
      m.Coprime (integralDivisorMoment m).natAbs →
      (m : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance m → m < 22)
    (N : ℕ) :
    ∃ m > N, ¬ m.Prime ∧ ∀ n, 2 ≤ n → m.Coprime n →
      (m : ℚ) * divisorVariance n ≠ (n : ℚ) * divisorVariance m := by
  obtain ⟨q, hqgt, hq, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N 22) (q := 8) (a := 7) (by decide) (by decide)
  have hN : N < q := (le_max_left N 22).trans_lt hqgt
  have h22 : 22 < q := (le_max_right N 22).trans_lt hqgt
  have h5 : Nat.Prime 5 := by decide
  have h5q : 5 ≠ q := by omega
  have hc : Nat.Coprime 5 q := (Nat.coprime_primes h5 hq).mpr h5q
  have hsq : Squarefree (5*q) :=
    (Nat.squarefree_mul hc).mpr ⟨h5.squarefree, hq.squarefree⟩
  have hq8 : q % 8 = 7 := by simpa [Nat.ModEq] using hqmod
  have hM := coprime_integralDivisorMoment_prime_mul h5 hq h5q (Or.inl (by decide)) (Or.inr hq8)
  refine ⟨5*q, by omega, Nat.not_prime_mul (by decide) hq.ne_one, ?_⟩
  intro n hn hcop heq
  have hlt := hbound (5*q) n (by omega) hn hcop hsq hM heq
  omega

end OMA.S_mo_337981

namespace OMA.S_mo_337981

open Finset

theorem coprime_integralDivisorMoment_prime_pow {p k : ℕ} (hp : p.Prime) (hk : ¬ p ∣ k) :
    (p^k).Coprime (integralDivisorMoment (p^k)).natAbs := by
  have hs (e : ℕ) (he : e ≠ 0) :
      (↑(∑ d ∈ (p^k).divisors, d^e) : ZMod p) = 1 := by
    rw [Nat.sum_divisors_prime_pow hp]
    push_cast
    rw [Finset.sum_range_succ']
    simp [he]
  have hs₁ : (↑(∑ d ∈ (p^k).divisors, d) : ZMod p) = 1 := by
    simpa using hs 1 (by decide)
  have hc : (p^k).divisors.card = k + 1 := by simp [Nat.divisors_prime_pow hp]
  have hmod : (integralDivisorMoment (p^k) : ZMod p) = (k : ZMod p) := by
    simp only [integralDivisorMoment, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      hs₁, hs 2 (by decide), hc, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
    ring
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hdz : (p : ℤ) ∣ integralDivisorMoment (p^k) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using hd
  apply hk
  apply (CharP.cast_eq_zero_iff (ZMod p) p k).mp
  rw [← hmod]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdz

theorem no_equal_scaled_variance_of_odd_prime_pow_with_count_bound
    {p k n cutoff : ℕ} (hp : p.Prime) (hodd : Odd k) (hk : ¬ p ∣ k) (hcut : cutoff ≤ p)
    (hn : 2 ≤ n) (hcop : (p^k).Coprime n)
    (hbound : (p^k : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance (p^k) →
      n.divisors.card^2 < cutoff * p^k) :
    (p^k : ℚ) * divisorVariance n ≠ (n : ℚ) * divisorVariance (p^k) := by
  intro heq
  have hm : 2 ≤ p^k := hp.two_le.trans (by
    have hkpos : 1 ≤ k := by obtain ⟨j, hj⟩ := hodd; omega
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hkpos)
  have hq : ((p^k : ℕ) : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance (p^k) := by
    simpa only [Nat.cast_pow] using heq
  have hdvd := divisor_card_sq_dvd_of_coprime_moment (p^k) n hm hn hcop
    (coprime_integralDivisorMoment_prime_pow hp hk) hq
  obtain ⟨j, hj⟩ := hodd
  have hfac : p^k = p * (p^j)^2 := by
    rw [show k = j * 2 + 1 by omega, pow_succ, pow_mul, mul_comm]
  have hcount : 0 < n.divisors.card := by
    exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hge := sq_ge_mul_of_squarefree_part_dvd (by omega : 0 < p^k) hcount
    hp.prime.squarefree hfac hdvd
  exact (not_le_of_gt (hbound heq)) ((Nat.mul_le_mul_right _ hcut).trans hge)

end OMA.S_mo_337981

namespace OMA.R_mo_337981_R2_H1_R1_H2_R1
open OMA.S_mo_337981 DivisorVarianceBounds

/-- Common factors of the input and its unnormalized divisor moment. -/
private def momentGcd (m : ℕ) := m.gcd (integralDivisorMoment m).natAbs
private def residual (m : ℕ) := m / momentGcd m

/-- Necessary congruence and squarefree-kernel bounds for a collision in this order. -/
private def OneSide (m n : ℕ) : Prop :=
  residual m ∣ n.divisors.card^2 ∧
  ∀ u v : ℕ, Squarefree u → residual m = u*v^2 → u < 22*momentGcd m

private theorem resid_pos {m : ℕ} (hm : 0 < m) : 0 < residual m := by
  have he : residual m * momentGcd m = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
  omega

private theorem weighted_kernel {m n u v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hc : m.Coprime n) (h : (m:ℚ)*divisorVariance n = (n:ℚ)*divisorVariance m)
    (hu : Squarefree u) (hv : residual m = u*v^2) :
    2*(u:ℚ) ≤ weight n * momentGcd m := by
  have hd := div_gcd_moment_dvd_divisor_card_sq m n hm hn hc h
  have hr := resid_pos (m:=m) (by omega)
  have ht : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩⟩
  have hnat := sq_ge_mul_of_squarefree_part_dvd hr ht hu hv hd
  have hq : (u:ℚ) * residual m ≤ (n.divisors.card:ℚ)^2 := by exact_mod_cast hnat
  have hh := collision_count_sq_weighted hm hn h
  have he : residual m * momentGcd m = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have heq : (residual m : ℚ) * momentGcd m = m := by exact_mod_cast he
  refine le_of_mul_le_mul_right ?_ (show (0:ℚ) < residual m by exact_mod_cast hr)
  calc
    2*(u:ℚ)*residual m = 2*((u:ℚ)*residual m) := by ring
    _ ≤ 2*(n.divisors.card:ℚ)^2 := by linarith only [hq]
    _ ≤ _ := hh
    _ = weight n * momentGcd m * residual m := by rw [← heq]; ring

private theorem oneSide_of_collision {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hc : m.Coprime n) (h : (m:ℚ)*divisorVariance n = (n:ℚ)*divisorVariance m) :
    OneSide m n := by
  have hd := div_gcd_moment_dvd_divisor_card_sq m n hm hn hc h
  refine ⟨hd,?_⟩
  intro u v hu hv
  have hr := resid_pos (m:=m) (by omega)
  have hnat := sq_ge_mul_of_squarefree_part_dvd hr (Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩⟩) hu hv hd
  have he : residual m * momentGcd m = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hh := hnat.trans_lt (collision_count_sq_lt22 hm hn h)
  exact Nat.lt_of_mul_lt_mul_right (show u * residual m < (22*momentGcd m)*residual m from hh.trans_eq (((congrArg (fun z : ℕ => 22*z) he).symm).trans (by ring)))

/-- Multiplying the two local divisor-count bounds uses coprimality only once for each small prime. -/
private def Joint (m n : ℕ) : Prop :=
  ∀ u a v b : ℕ, Squarefree u → residual m = u*a^2 →
    Squarefree v → residual n = v*b^2 → 35*(u*v) ≤ 384*(momentGcd m*momentGcd n)

private theorem joint_of_collision {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hc : m.Coprime n) (h : (m:ℚ)*divisorVariance n = (n:ℚ)*divisorVariance m) :
    Joint m n := by
  intro u a v b hu ha hv hb
  have A := weighted_kernel hm hn hc h hu ha
  have B := weighted_kernel hn hm hc.symm h.symm hv hb
  have AB := mul_le_mul A B (by positivity) ((show 0 ≤ 2*(u:ℚ) by positivity).trans A)
  have w := weight_pair_le hc
  have G : 0 ≤ (momentGcd m:ℚ)*momentGcd n := by positivity
  have hab : (35:ℚ)*((u:ℚ)*v) ≤ 384*((momentGcd m:ℚ)*momentGcd n) := by
    nlinarith only [AB, mul_le_mul_of_nonneg_right w G]
  exact_mod_cast hab

/-- Every bound is exceeded by a composite score isolated from all coprime
arguments at least two. The construction uses 5 times a prime of residue 7 modulo 8. -/
theorem arbitrarily_large_isolated_composite (N : ℕ) :
    ∃ m > N, ¬ m.Prime ∧ ∀ n, 2 ≤ n → m.Coprime n →
    (m:ℚ)*divisorVariance n ≠ (n:ℚ)*divisorVariance m := by
  apply exists_gt_composite_variance_isolated _ N
  intro m n hm hn hc hsf hg eq
  have hside := (oneSide_of_collision hm hn hc eq).2 m 1 hsf
  simpa [residual,momentGcd,hg.gcd_eq_one] using hside (by simp [residual,momentGcd,hg.gcd_eq_one])

theorem odd_prime_power_isolated {p k n : ℕ} (hp : p.Prime) (hodd : Odd k)
    (hk : ¬ p ∣ k) (hlarge : 22 ≤ p) (hn : 2 ≤ n) (hc : (p^k).Coprime n) :
    (p^k : ℚ)*divisorVariance n ≠ (n:ℚ)*divisorVariance (p^k) := by
  apply no_equal_scaled_variance_of_odd_prime_pow_with_count_bound hp hodd hk hlarge hn hc
  intro eq
  have hkpos : 0 < k := by
    by_contra! hz
    have hk0 : k = 0 := by omega
    subst k
    simp at hodd
  have hpk : 2 ≤ p^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    rw [pow_succ]; have ht : 0 < p^j := pow_pos hp.pos _
    nlinarith
  apply collision_count_sq_lt22 hpk hn
  exact_mod_cast eq

/-- Pairs containing a squarefree integer after the individual and joint tests. -/
def H1 : Prop :=
  let g (k : ℕ) := k.gcd ((k.divisors.card : ℤ) * (↑(∑ d ∈ k.divisors, d^2) : ℤ) -
      (↑(∑ d ∈ k.divisors, d) : ℤ)^2).natAbs
  let r (k : ℕ) := k / g k
  let side (a b : ℕ) := r a ∣ b.divisors.card^2 ∧ ∀ u v : ℕ,
    Squarefree u → r a = u*v^2 → u < 22*g a
  let joint (a b : ℕ) := ∀ u i v j : ℕ, Squarefree u → r a = u*i^2 →
    Squarefree v → r b = v*j^2 → 35*(u*v) ≤ 384*(g a*g b)
  ∀ m n : ℕ, 2 ≤ m → m<n → m.Coprime n → ¬ m.Prime → ¬ n.Prime →
  (Squarefree m ∨ Squarefree n) → side m n → side n m → joint m n →
  (m:ℚ)*divisorVariance n ≠ (n:ℚ)*divisorVariance m

/-- Pairs for which both integers have a repeated prime factor after the same tests. -/
def H2 : Prop :=
  let g (k : ℕ) := k.gcd ((k.divisors.card : ℤ) * (↑(∑ d ∈ k.divisors, d^2) : ℤ) -
      (↑(∑ d ∈ k.divisors, d) : ℤ)^2).natAbs
  let r (k : ℕ) := k / g k
  let side (a b : ℕ) := r a ∣ b.divisors.card^2 ∧ ∀ u v : ℕ,
    Squarefree u → r a = u*v^2 → u < 22*g a
  let joint (a b : ℕ) := ∀ u i v j : ℕ, Squarefree u → r a = u*i^2 →
    Squarefree v → r b = v*j^2 → 35*(u*v) ≤ 384*(g a*g b)
  ∀ m n : ℕ, 2 ≤ m → m<n → m.Coprime n → ¬ m.Prime → ¬ n.Prime →
  ¬ Squarefree m → ¬ Squarefree n → side m n → side n m → joint m n →
  (m:ℚ)*divisorVariance n ≠ (n:ℚ)*divisorVariance m

theorem main : H1 → H2 → OMA.R_mo_337981_R2_H1_R1.H2 := by
  intro h1 h2 m n hm hlt hc hmp hnp eq
  have hn : 2 ≤ n := by omega
  have a := oneSide_of_collision hm hn hc eq
  have b := oneSide_of_collision hn hm hc.symm eq.symm
  have j := joint_of_collision hm hn hc eq
  by_cases s : Squarefree m ∨ Squarefree n
  · exact h1 m n hm hlt hc hmp hnp s a b j eq
  · exact h2 m n hm hlt hc hmp hnp (fun h => s (.inl h)) (fun h => s (.inr h)) a b j eq

end OMA.R_mo_337981_R2_H1_R1_H2_R1
