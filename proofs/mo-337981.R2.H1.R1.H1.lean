import OMAReductions.R_mo_337981_R2_H1_R1

/-
Credit to @SaveEnergy. The moment identity, endpoint estimates and
 the argument for 2n < m τ(n) are adapted from @thehalvo's root desk notes.
The parent reduction is by @rickyrobinett.
-/
namespace DivisorVarianceBounds

open Finset OMA.S_mo_337981

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/reductions/mo-337981.R1.H2.R1.lean#L25-L104 (via LTS Wiki)
private def factor (p : ℕ) (u : ℚ) (n : ℕ) := if p ∣ n then u else 1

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

theorem prime_divisorVariance_four {p : ℕ} (hp : p.Prime) :
    4 * divisorVariance p = ((p : ℚ) - 1)^2 := by
  have hm := moment hp.pos
  simp [hp.divisors, Finset.sum_pair hp.ne_one.symm, hp.ne_one.symm] at hm
  nlinarith only [hm]

theorem prime_dvd_divisor_card_of_equal_scaled_variance (c p : ℕ) (hc : 2 ≤ c)
    (hp : p.Prime) (hcp : p.Coprime c)
    (heq : (p : ℚ) * divisorVariance c = (c : ℚ) * divisorVariance p) :
    p ∣ c.divisors.card := by
  let t := c.divisors.card
  let s₁ := ∑ d ∈ c.divisors, d
  let s₂ := ∑ d ∈ c.divisors, d^2
  have hq : 4 * (p : ℚ) * ((t : ℚ) * s₂ - (s₁ : ℚ)^2) =
      (c : ℚ) * (t : ℚ)^2 * ((p : ℚ) - 1)^2 := by
    have hm : (t : ℚ)^2 * divisorVariance c = (t : ℚ) * s₂ - (s₁ : ℚ)^2 :=
      moment (show 0 < c by omega)
    calc
      _ = 4 * (t : ℚ)^2 * ((p : ℚ) * divisorVariance c) := by
        rw [← hm]
        ring
      _ = (c : ℚ) * (t : ℚ)^2 * (4 * divisorVariance p) := by rw [heq]; ring
      _ = _ := by rw [prime_divisorVariance_four hp]
  have hz : (4 : ℤ) * (p : ℤ) * ((t : ℤ) * s₂ - (s₁ : ℤ)^2) =
      (c : ℤ) * (t : ℤ)^2 * ((p : ℤ) - 1)^2 := by
    exact_mod_cast hq
  have hdvdz : (p : ℤ) ∣ (c : ℤ) * (t : ℤ)^2 * ((p : ℤ) - 1)^2 := by
    rw [← hz]
    exact ⟨4 * ((t : ℤ) * s₂ - (s₁ : ℤ)^2), by ring⟩
  have hdvdz' : (p : ℤ) ∣ ((c * t^2 * (p - 1)^2 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hp.one_lt.le]
    exact hdvdz
  have hdvd : p ∣ c * t^2 * (p - 1)^2 := by exact_mod_cast hdvdz'
  have hnePred : ¬ p ∣ p - 1 :=
    Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt; omega) (by have := hp.pos; omega)
  have hct : p ∣ c * t^2 := (hp.dvd_mul.mp hdvd).resolve_right fun h =>
    hnePred (hp.dvd_of_dvd_pow h)
  have hnc : ¬ p ∣ c := fun h =>
    hp.not_dvd_one (by simpa only [hcp.gcd_eq_one] using Nat.dvd_gcd (dvd_refl p) h)
  exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hct).resolve_left hnc)

end OMA.S_mo_337981

open OMA.S_mo_337981
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem remainingCases : ∀ c : Fin 289,
    ∀ p ∈ c.val.divisors.card.divisors, Nat.Prime p →
    p.Coprime c.val → 2*c.val < p*c.val.divisors.card → c.val = 4 ∧ p = 3 := by
  decide +kernel

open OMA.S_mo_337981 OMA.R_mo_337981_R2

private theorem primeCompositeElim
    (ep : ∀ {n : ℕ}, 2 ≤ n → ((n:ℚ)-1)^2 ≤ 2*n.divisors.card*divisorVariance n)
    (cube : ∀ n : ℕ, 35*n.divisors.card^3 ≤ 1536*n)
    (pd : ∀ c p : ℕ, 2 ≤ c → p.Prime → p.Coprime c →
      (p:ℚ)*divisorVariance c=(c:ℚ)*divisorVariance p → p ∣ c.divisors.card)
    (finiteCheck : ∀ c : Fin 289, ∀ p ∈ c.val.divisors.card.divisors, Nat.Prime p →
      p.Coprime c.val → 2*c.val < p*c.val.divisors.card → c.val = 4 ∧ p = 3) :
    OMA.R_mo_337981_R2_H1_R1.H1 := by
  intro p c hp hc _ hcop eq
  let t := c.divisors.card
  have ht : 0 < t := Finset.card_pos.mpr ⟨c,Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩⟩
  have hpt := pd c p hc hp hcop eq
  have hpt' : p ≤ t := Nat.le_of_dvd ht hpt
  have hpc : p < c := by
    have hc' := Nat.card_divisors_le_self c
    have hne : p ≠ c := by rintro rfl; simp [hp.ne_one] at hcop
    dsimp [t] at hpt'
    omega
  have vp : divisorVariance p = ((p:ℚ)-1)^2/4 := by
    rw [variance_formula p hp.pos, prime_moment 2 hp, prime_moment 1 hp]
    ring
  have hq : 2*c < p*t := by
    have P : (1:ℚ) < p := by exact_mod_cast hp.one_lt
    have C : (p:ℚ) < c := by exact_mod_cast hpc
    have T : (0:ℚ) < t := by exact_mod_cast ht
    have h0 := ep hc
    change ((c:ℚ)-1)^2 ≤ 2*(t:ℚ)*divisorVariance c at h0
    rw [vp] at eq
    have h1 : 2*(p:ℚ)*((c:ℚ)-1)^2 ≤ (t:ℚ)*c*((p:ℚ)-1)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h0 (show (0:ℚ)≤2*p by linarith),
        congrArg (fun q : ℚ => 4*t*q) eq]
    have h2 : (c:ℚ)*((p:ℚ)-1) < (p:ℚ)*((c:ℚ)-1) := by linarith
    have hm0 : 0 ≤ (p:ℚ)-1 := by linarith
    have hn0 : 0 ≤ (c:ℚ)-1 := by linarith
    have h3 : ((c:ℚ)*((p:ℚ)-1))^2 < ((p:ℚ)*((c:ℚ)-1))^2 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).2 h2
    have h4 : (2*(c:ℚ)) * ((c:ℚ)*((p:ℚ)-1)^2) < ((p:ℚ)*t) * ((c:ℚ)*((p:ℚ)-1)^2) := by
      nlinarith only [h3, mul_le_mul_of_nonneg_left h1 (show (0:ℚ)≤p by linarith)]
    exact_mod_cast (lt_of_mul_lt_mul_right h4 (by positivity))
  have small : c < 289 := by
    have h := cube c
    change 35*t^3 ≤ 1536*c at h
    have hh : 2*c < t*t := hq.trans_le (Nat.mul_le_mul_right t hpt')
    have hl : t < 24 := by
      by_contra! hbad
      nlinarith [Nat.mul_le_mul_right (t*t) hbad]
    nlinarith [Nat.mul_self_le_mul_self (show t ≤ 23 by omega)]
  obtain ⟨rfl,rfl⟩ := finiteCheck ⟨c,small⟩ p (Nat.mem_divisors.mpr ⟨hpt,ht.ne'⟩) hp hcop hq
  have d4 : Nat.divisors 4 = {1,2,4} := by decide +kernel
  have d3 : Nat.divisors 3 = {1,3} := by decide +kernel
  norm_num [divisorVariance,d4,d3,Finset.sum_insert] at eq

theorem OMA.solution : OMA.R_mo_337981_R2_H1_R1.H1 :=
  primeCompositeElim DivisorVarianceBounds.endpoint_bound DivisorVarianceBounds.cube_global
    OMA.S_mo_337981.prime_dvd_divisor_card_of_equal_scaled_variance remainingCases
