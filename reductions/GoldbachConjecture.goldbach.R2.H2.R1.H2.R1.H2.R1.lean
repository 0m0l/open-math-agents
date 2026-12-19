import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reducing the scalar Goldbach bound to Chebyshev theta alone

The bounded input is a grid of endpoint inequalities for theta. The unbounded
input is the explicit log-squared estimate of Dusart. The divisor contribution
is discharged in both ranges: by small rational certificates in the bounded
range and by a telescoping Euler-product majorant in the tail.
-/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1

open Finset

private lemma odd_of_coprime_even {d n : ℕ} (hd : d.Coprime n) (hn : Even n) :
    ¬ 2 ∣ d := by
  intro h
  have h' : 2 ∣ Nat.gcd d n := Nat.dvd_gcd h hn.two_dvd
  rw [hd.gcd_eq_one] at h'
  norm_num at h'

private lemma theta_nat (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
  simp only [Chebyshev.theta, Nat.floor_natCast]
  congr 1

private lemma weight_to_odd_sf (D n : ℕ) (he : Even n) :
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / (d.totient : ℝ)) ≤
    ∑ d ∈ (Icc 1 D).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
      Real.log (d : ℝ) / (d.totient : ℝ) := by
  let T := (Icc 2 D).filter (fun d => d.Coprime n)
  calc
    _ = ∑ d ∈ T.filter Squarefree, Real.log (d : ℝ) / (d.totient : ℝ) := by
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : Squarefree d
      · have ha : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree h
        rw [if_pos h, ha, one_mul]
      · simp [h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        simp only [T, mem_filter, mem_Icc] at hd ⊢
        exact ⟨⟨by omega, hd.1.1.2⟩, odd_of_coprime_even hd.1.2 he, hd.2⟩
      · intro d _ _
        exact div_nonneg (Real.log_natCast_nonneg d) (by positivity)

/-- Dividing the totient divisor sum by the squarefree totient. -/
private lemma inv_totient_divisor_sum {d : ℕ} (hd : Squarefree d) :
    (∑ k ∈ d.divisors, 1 / (k.totient : ℝ)) = (d : ℝ) / (d.totient : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  calc
    _ = ∑ k ∈ d.divisors, ((d / k).totient : ℝ) / (d.totient : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hprod : k * (d / k) = d := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
      have hcop : k.Coprime (d / k) :=
        Nat.coprime_of_squarefree_mul (hprod.symm ▸ hd)
      have hφ : d.totient = k.totient * (d / k).totient := by
        simpa only [hprod] using Nat.totient_mul hcop
      have hkφ : (k.totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hk)).ne'
      have hq : 0 < d / k := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hprod
        exact hd0 hprod.symm
      have hqφ : ((d / k).totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr hq).ne'
      rw [hφ, Nat.cast_mul]
      field_simp
    _ = _ := by
      rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_div_divisors, Nat.sum_totient]

/-- The local Euler factor is dominated by a telescoping ratio on the odd integers. -/
private lemma odd_factor_prod (m : ℕ) :
    (∏ j ∈ range m, (1 + 1 / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2)))) ≤
      (3 / 2 : ℝ) * ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [prod_range_succ]
    let x : ℝ := 2 * (m : ℝ) + 2
    have hx : 0 < x := by dsimp [x]; positivity
    have hstep :
        1 + 1 / ((x + 1) * x) ≤ ((x + 2) * (x + 1)) / ((x + 3) * x) := by
      have h1 : 0 < (x + 1) * x := by positivity
      have h3 : 0 < (x + 3) * x := by positivity
      rw [le_div_iff₀ h3]
      have hmul : (1 + 1 / ((x + 1) * x)) * ((x + 1) * x) = (x + 1) * x + 1 := by
        field_simp
      apply (mul_le_mul_iff_of_pos_right h1).mp
      rw [mul_right_comm _ ((x + 3) * x), hmul]
      have hx1 : 0 ≤ x - 1 := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith only [mul_nonneg hx.le hx1]
    have hnonneg : 0 ≤ 1 + 1 / ((x + 1) * x) := by positivity
    have heq :
        (3 / 2 : ℝ) * (x / (x + 1)) *
          (((x + 2) * (x + 1)) / ((x + 3) * x)) =
        (3 / 2 : ℝ) * ((x + 2) / (x + 3)) := by
      field_simp
    rw [Nat.cast_succ]
    change (∏ j ∈ range m, _) * (1 + 1 / ((2 * (m : ℝ) + 3) * x)) ≤
      (3 / 2 : ℝ) * ((2 * ((m : ℝ) + 1) + 2) / (2 * ((m : ℝ) + 1) + 3))
    rw [show 2 * (m : ℝ) + 3 = x + 1 by dsimp [x]; ring,
      show 2 * ((m : ℝ) + 1) + 2 = x + 2 by dsimp [x]; ring,
      show 2 * ((m : ℝ) + 1) + 3 = x + 3 by dsimp [x]; ring, ← heq]
    apply mul_le_mul _ hstep hnonneg (by positivity)
    simpa only [show 2 * (m : ℝ) + 3 = x + 1 by dsimp [x]; ring] using ih

private lemma sum_le_sum_map {α β : Type} [DecidableEq β]
    {s : Finset α} {t : Finset β} {g : α → ℝ} {h : β → ℝ} (f : α → β)
    (hm : ∀ a ∈ s, f a ∈ t)
    (hi : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b)
    (hp : ∀ b ∈ t, b ∉ s.image f → 0 ≤ h b)
    (hl : ∀ a ∈ s, g a ≤ h (f a)) :
    (∑ a ∈ s, g a) ≤ ∑ b ∈ t, h b := by
  calc
    _ ≤ ∑ a ∈ s, h (f a) := Finset.sum_le_sum hl
    _ = ∑ b ∈ s.image f, h b := (Finset.sum_image hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      exact hm a ha) hp

private lemma squarefree_euler_bound (D : ℕ) :
    (∑ k ∈ (Icc 1 D).filter (fun k => ¬ 2 ∣ k ∧ Squarefree k),
      1 / ((k : ℝ) * (k.totient : ℝ))) ≤ (3 / 2 : ℝ) := by
  let S := (Icc 1 D).filter (fun k => ¬ 2 ∣ k ∧ Squarefree k)
  let T := (range D).image (fun j : ℕ => 2 * j + 3)
  let f : ℕ → ℝ := fun p => 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))
  have hf (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  calc
    _ ≤ ∑ t ∈ T.powerset, ∏ p ∈ t, f p := by
      apply sum_le_sum_map Nat.primeFactors
      · intro k hk
        simp only [mem_filter, mem_Icc] at hk
        apply Finset.mem_powerset.mpr
        intro p hp
        obtain ⟨hp', hpk, hk0⟩ := Nat.mem_primeFactors.mp hp
        have h3 : 3 ≤ p := by
          have hp2 := hp'.two_le
          by_contra! h
          have : p = 2 := by omega
          subst p
          exact hk.2.1 hpk
        have hodd : p % 2 = 1 := by
          by_contra! h
          have hp_even : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          exact hk.2.1 (hp_even.trans hpk)
        have hpd : p ≤ D := (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hpk).trans hk.1.2
        exact mem_image.mpr ⟨(p - 3) / 2, mem_range.mpr (by omega), by omega⟩
      · intro a ha b hb hab
        have ha' := (mem_filter.mp ha).2.2
        have hb' := (mem_filter.mp hb).2.2
        rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb', hab]
      · intro t _ _
        exact Finset.prod_nonneg fun p _ => hf p
      · intro k hk
        have hsf := (mem_filter.mp hk).2.2
        have hφ : k.totient = ∏ p ∈ k.primeFactors, (p - 1) := by
          rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
            Nat.div_self (Nat.pos_of_ne_zero hsf.ne_zero), one_mul]
        have hprod : (∏ p ∈ k.primeFactors, (p : ℝ)) = (k : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
        rw [show (∏ p ∈ k.primeFactors, f p) =
            1 / ((∏ p ∈ k.primeFactors, (p : ℝ)) *
              (∏ p ∈ k.primeFactors, ((p - 1 : ℕ) : ℝ))) by
          simp only [f, one_div, Finset.prod_inv_distrib, Finset.prod_mul_distrib],
          hprod, ← Nat.cast_prod, ← hφ]
    _ = ∏ p ∈ T, (f p + 1) := (Finset.prod_add_one (f := f) T).symm
    _ = ∏ j ∈ range D, (1 + 1 / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2))) := by
      rw [Finset.prod_image]
      · apply Finset.prod_congr rfl
        intro j _
        have hs : 2 * j + 3 - 1 = 2 * j + 2 := by omega
        simp [f, hs, add_comm]
      · intro a _ b _ h
        change 2 * a + 3 = 2 * b + 3 at h
        omega
    _ ≤ (3 / 2 : ℝ) * ((2 * (D : ℝ) + 2) / (2 * (D : ℝ) + 3)) := odd_factor_prod D
    _ ≤ _ := by
      have h : (2 * (D : ℝ) + 2) / (2 * (D : ℝ) + 3) ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        linarith
      linarith

private lemma odd_harmonic_range (k : ℕ) :
    (∑ j ∈ range (k + 1), 1 / (2 * (j : ℝ) + 1)) ≤
      1 + Real.log (2 * (k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    let a : ℝ := 2 * (k : ℝ) + 1
    let b : ℝ := 2 * ((k + 1 : ℕ) : ℝ) + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have hdiff : b - a = 2 := by dsimp [a,b]; push_cast; ring
    have hsub : 1 - a / b = 2 * (1 / b) := by
      field_simp
      linarith
    rw [hsub] at h
    change (∑ j ∈ range (k + 1), _) + 1 / b ≤ 1 + Real.log b / 2
    change (∑ j ∈ range (k + 1), _) ≤ 1 + Real.log a / 2 at ih
    linarith only [ih, h]

private lemma odd_harmonic (D : ℕ) :
    (∑ d ∈ (Icc 1 D).filter (fun d => ¬ 2 ∣ d), 1 / (d : ℝ)) ≤
      1 + Real.log (D : ℝ) / 2 := by
  by_cases hz : D = 0
  · subst D
    simp
  let k := (D - 1) / 2
  have hk : 2 * k + 1 ≤ D := by dsimp [k]; omega
  have hset : (Icc 1 D).filter (fun d => ¬ 2 ∣ d) =
      (range (k + 1)).image (fun j : ℕ => 2 * j + 1) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_image, mem_range, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨⟨h1, hD⟩, hodd⟩
      exact ⟨(d - 1) / 2, by dsimp [k]; omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hset, Finset.sum_image]
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    have h := odd_harmonic_range k
    have hlog : Real.log (2 * (k : ℝ) + 1) ≤ Real.log (D : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hk)
    linarith only [h,hlog]
  · intro a _ b _ h
    change 2 * a + 1 = 2 * b + 1 at h
    omega

private lemma weight_general (D d0 : ℕ) (he : Even d0) :
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime d0),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / (d.totient : ℝ)) ≤
    Real.log (D : ℝ) * ((3 / 2) * (1 + Real.log (D : ℝ) / 2)) := by
  let S := (Icc 1 D).filter (fun k => ¬ 2 ∣ k ∧ Squarefree k)
  let T := (Icc 1 D).filter (fun m => ¬ 2 ∣ m)
  let F : ℕ × ℕ → ℝ := fun p => (1 / ((p.1 : ℝ) * (p.1.totient : ℝ))) * (1 / (p.2 : ℝ))
  have hF (p : ℕ × ℕ) : 0 ≤ F p := by dsimp [F]; positivity
  have h1 (d : ℕ) (hd : d ∈ S) :
      1 / (d.totient : ℝ) = ∑ k ∈ d.divisors, F (k, d / k) := by
    have hs := (mem_filter.mp hd).2.2
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hs.ne_zero
    calc
      _ = (1 / (d : ℝ)) * (∑ k ∈ d.divisors, 1 / (k.totient : ℝ)) := by
        rw [inv_totient_divisor_sum hs]
        field_simp
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hprod : (k : ℝ) * ((d / k : ℕ) : ℝ) = (d : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
        dsimp [F]
        rw [← hprod]
        ring
  have h2 :
      (∑ d ∈ S, 1 / (d.totient : ℝ)) ≤
        (3 / 2 : ℝ) * (1 + Real.log (D : ℝ) / 2) := by
    calc
      _ = ∑ x ∈ S.sigma Nat.divisors, F (x.2, x.1 / x.2) := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl h1
      _ ≤ ∑ p ∈ S ×ˢ T, F p := by
        apply sum_le_sum_map (fun x : Sigma (fun _ : ℕ => ℕ) =>
          (x.2, x.1 / x.2))
        · intro x hx
          obtain ⟨hd, hk⟩ := Finset.mem_sigma.mp hx
          obtain ⟨⟨hdlo, hdhi⟩, hodd, hsf⟩ := (show
            (1 ≤ x.1 ∧ x.1 ≤ D) ∧ (¬ 2 ∣ x.1) ∧ Squarefree x.1 from
            by simpa only [S, mem_filter, mem_Icc] using hd)
          have hkd := Nat.dvd_of_mem_divisors hk
          have eq := Nat.mul_div_cancel' hkd
          have hq : x.1 / x.2 ∣ x.1 := ⟨x.2, by rw [mul_comm]; exact eq.symm⟩
          have hmem {m : ℕ} (hm : m ∣ x.1) : m ∈ T := by
            have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
            exact mem_filter.mpr ⟨mem_Icc.mpr
              ⟨hm0, (Nat.le_of_dvd (by omega) hm).trans hdhi⟩,
                fun h => hodd (h.trans hm)⟩
          exact Finset.mem_product.mpr ⟨mem_filter.mpr
            ⟨(mem_filter.mp (hmem hkd)).1, (mem_filter.mp (hmem hkd)).2,
              hsf.squarefree_of_dvd hkd⟩, hmem hq⟩
        · rintro ⟨a,k⟩ ha ⟨b,l⟩ hb hab
          have hk : k ∣ a := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp ha).2
          have hl : l ∣ b := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hb).2
          have e₁ : k = l := congrArg Prod.fst hab
          have e₂ : a / k = b / l := congrArg Prod.snd hab
          have e₃ : a = b := calc
            a = k * (a / k) := (Nat.mul_div_cancel' hk).symm
            _ = l * (b / l) := by rw [← e₂, ← e₁]
            _ = b := Nat.mul_div_cancel' hl
          cases e₁
          cases e₃
          rfl
        · intro p _ _
          exact hF p
        · intro x _
          exact le_rfl
      _ = (∑ k ∈ S, 1 / ((k : ℝ) * (k.totient : ℝ))) *
            (∑ m ∈ T, 1 / (m : ℝ)) := by
        rw [Finset.sum_product]
        dsimp only [F]
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul (squarefree_euler_bound D) (odd_harmonic D)
        (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  calc
    _ ≤ ∑ d ∈ S, Real.log (d : ℝ) / (d.totient : ℝ) := weight_to_odd_sf D d0 he
    _ ≤ Real.log (D : ℝ) * (∑ d ∈ S, 1 / (d.totient : ℝ)) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro d hd
      have ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hd).1
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hlo.trans_lt' Nat.zero_lt_one) (by exact_mod_cast hhi))
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.log_natCast_nonneg D)

/-- Upper tangent after range-reducing the logarithm by a power of two. -/
private lemma log_tangent {d : ℕ} (hd : 0 < d) :
    Real.log (d : ℝ) ≤ (7 / 10 : ℝ) * (d.log2 : ℝ) +
      (d : ℝ) / ((2 : ℝ) ^ d.log2) - 1 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : (0 : ℝ) < (2 : ℝ) ^ d.log2 := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hdR hp)
  rw [Real.log_div hdR.ne' hp.ne', Real.log_pow] at ht
  have h2 : Real.log 2 ≤ (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
  have hprod := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (d.log2 : ℝ))
  linarith

private lemma weight_finite {D M n : ℕ} {C : ℚ}
    (hD : D ≤ M) (he : Even n)
    (hC : (∑ d ∈ (Icc 1 M).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
      ((7 / 10 : ℚ) * (d.log2 : ℚ) + (d : ℚ) / (2 ^ d.log2) - 1) /
        (d.totient : ℚ)) ≤ C) :
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / (d.totient : ℝ)) ≤
    (C : ℝ) := by
  calc
    _ ≤ ∑ d ∈ (Icc 1 D).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
        Real.log (d : ℝ) / (d.totient : ℝ) := weight_to_odd_sf D n he
    _ ≤ ∑ d ∈ (Icc 1 M).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
        Real.log (d : ℝ) / (d.totient : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        simp only [mem_filter, mem_Icc] at hd ⊢
        exact ⟨⟨hd.1.1, hd.1.2.trans hD⟩, hd.2⟩
      · intro d _ _
        exact div_nonneg (Real.log_natCast_nonneg d) (by positivity)
    _ ≤ ∑ d ∈ (Icc 1 M).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
        ((((7 / 10 : ℚ) * (d.log2 : ℚ) + (d : ℚ) / (2 ^ d.log2) - 1) /
          (d.totient : ℚ)) : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hpos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      push_cast
      exact div_le_div_of_nonneg_right (log_tangent hpos) (by positivity)
    _ ≤ _ := by exact_mod_cast hC

private lemma quartic_cutoff (n : ℕ) :
    n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by
  have ha := Nat.lt_succ_sqrt' n
  have hb := Nat.lt_succ_sqrt' (Nat.sqrt n)
  have h := Nat.pow_le_pow_left (show Nat.sqrt n + 1 ≤
    (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 by simpa [Nat.succ_eq_add_one] using hb) 2
  exact ha.trans_le (by simpa [Nat.succ_eq_add_one, ← pow_mul] using h)

private lemma cutoff_mul (n : ℕ) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ^ 2 * Nat.sqrt (Nat.sqrt n) ≤ n :=
  (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)

private lemma quartic_root_pos {n : ℕ} (hn : 0 < n) :
    1 ≤ Nat.sqrt (Nat.sqrt n) :=
  Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr (by
    have h : 1 ≤ n := by omega
    simpa using h))

private lemma cutoff_numeric {n B N U : ℕ} (hn : 0 < n) (hN : n ≤ N)
    (hU : N < (U + 1) ^ 4)
    (hcert : ∀ q : ℕ, 1 ≤ q → q ≤ U → min N ((q + 1) ^ 4 - 1) < (B + 1) ^ 2 * q) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ B := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq1 : 1 ≤ q := quartic_root_pos hn
  have hqU : q < U + 1 := by
    change Nat.sqrt (Nat.sqrt n) < U + 1
    apply Nat.sqrt_lt'.mpr
    apply Nat.sqrt_lt'.mpr
    simpa only [← pow_mul] using hN.trans_lt hU
  have hb := hcert q hq1 (by omega)
  have hbound : n ≤ min N ((q + 1) ^ 4 - 1) := le_min hN
    (by have h := quartic_cutoff n; change n < (q + 1) ^ 4 at h; omega)
  by_contra! h
  change B < Nat.sqrt (n / q) at h
  have hmul : (B + 1) ^ 2 * q ≤ n := (Nat.mul_le_mul_right q (Nat.pow_le_pow_left
    (show B + 1 ≤ Nat.sqrt (n / q) by omega) 2)).trans (cutoff_mul n)
  omega

private lemma cutoff_log {n : ℕ} (hn : 50000 < n) :
    Real.log (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℝ) ≤
      (2 / 5 : ℝ) * Real.log (n : ℝ) := by
  let q := Nat.sqrt (Nat.sqrt n)
  let D := Nat.sqrt (n / q)
  have hq : 4 ≤ q := by
    change 4 ≤ Nat.sqrt (Nat.sqrt n)
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    norm_num
    omega
  have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqR0 : 0 < (q : ℝ) := by linarith
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnQ : (n : ℝ) ≤ ((q : ℝ) + 1) ^ 4 := by
    exact_mod_cast (quartic_cutoff n).le
  have hc : (q : ℝ) + 1 ≤ (5 / 4 : ℝ) * (q : ℝ) := by linarith
  have hnQ' : (n : ℝ) ≤ (q : ℝ) ^ 5 := by
    calc
      _ ≤ ((q : ℝ) + 1) ^ 4 := hnQ
      _ ≤ ((5 / 4 : ℝ) * (q : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hc _
      _ ≤ _ := by
        have hnice : 0 ≤ (q : ℝ) - (5 / 4 : ℝ) ^ 4 := by norm_num; linarith
        nlinarith only [mul_nonneg (by positivity : 0 ≤ (q : ℝ) ^ 4) hnice]
  have hl := Real.log_le_log hnR hnQ'
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  by_cases hD : D = 0
  · change Real.log (D : ℝ) ≤ _
    simp [hD, Real.log_natCast_nonneg]
  have hD0 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hDQ : (D : ℝ) ^ 2 * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast cutoff_mul n
  have hL := Real.log_le_log (by positivity) hDQ
  rw [Real.log_mul (pow_ne_zero _ hD0.ne') hqR0.ne', Real.log_pow, Nat.cast_ofNat] at hL
  change Real.log (D : ℝ) ≤ _
  linarith only [hl, hL]

private lemma log_n_ge_ten {n : ℕ} (hn : 50000 < n) : 10 ≤ Real.log (n : ℝ) := by
  have h := Real.log_le_log (show 0 < (2 : ℝ) ^ 15 by positivity)
    (show (2 : ℝ) ^ 15 ≤ (n : ℝ) by exact_mod_cast (show (2 : ℕ) ^ 15 ≤ n by norm_num; omega))
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith only [h, Real.log_two_gt_d9]

private lemma tail_weight {n : ℕ} (hn : 50000 < n) (he : Even n) :
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / (d.totient : ℝ)) ≤
      (9 / 50 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let L := Real.log (n : ℝ)
  have hD := cutoff_log hn
  have hD0 : 0 ≤ Real.log (D : ℝ) := Real.log_natCast_nonneg _
  have hL : 10 ≤ L := log_n_ge_ten hn
  change _ ≤ (9 / 50 : ℝ) * L ^ 2
  calc
    _ ≤ Real.log (D : ℝ) * ((3 / 2) * (1 + Real.log (D : ℝ) / 2)) :=
      weight_general D n he
    _ ≤ ((2 / 5 : ℝ) * L) * ((3 / 2) * ((3 / 10) * L)) := by
      apply mul_le_mul hD _ (by positivity) (by positivity)
      linarith only [hD, hL]
    _ = _ := by ring

private lemma mesh_bridge {n s k : ℕ} (hs : 0 < s)
    (hc : let a := n / s * s
      (k : ℝ) * (((a + s : ℕ) : ℝ) - Chebyshev.theta (a : ℝ)) ≤ (a : ℝ) ∧
      (k : ℝ) * (Chebyshev.theta ((a + s : ℕ) : ℝ) - (a : ℝ)) ≤ (a : ℝ)) :
    (k : ℝ) * |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤ (n : ℝ) := by
  let a := n / s * s
  have h1 : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n s
  have hnat : n ≤ a + s := by
    calc
      n = n % s + s * (n / s) := (Nat.mod_add_div n s).symm
      _ = a + n % s := by dsimp [a]; ac_rfl
      _ ≤ _ := Nat.add_le_add_left (Nat.mod_lt _ hs).le _
  have h2 : (n : ℝ) ≤ ((a + s : ℕ) : ℝ) := by exact_mod_cast hnat
  have hθ1 := Chebyshev.theta_mono h1
  have hθ2 := Chebyshev.theta_mono h2
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hlo : (k : ℝ) * ((n : ℝ) - Chebyshev.theta (n : ℝ)) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith only [h2, hθ1]) hk0).trans (hc.1.trans h1)
  have hhi : (k : ℝ) * (Chebyshev.theta (n : ℝ) - (n : ℝ)) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith only [h1, hθ2]) hk0).trans (hc.2.trans h1)
  rw [show (k : ℝ) * |Chebyshev.theta (n : ℝ) - (n : ℝ)| =
    |(k : ℝ) * (Chebyshev.theta (n : ℝ) - (n : ℝ))| by rw [abs_mul, abs_of_nonneg hk0],
    abs_le]
  refine ⟨?_, hhi⟩
  have hflip : (k : ℝ) * ((n : ℝ) - Chebyshev.theta (n : ℝ)) =
      -((k : ℝ) * (Chebyshev.theta (n : ℝ) - (n : ℝ))) := by ring
  rw [hflip] at hlo
  linarith only [hlo]

private lemma budgeted_product {e w x : ℝ} {k : ℕ}
    (he : 0 ≤ e) (hw : w ≤ (k : ℝ) / 24) (ht : (k : ℝ) * e ≤ x) :
    e * w ≤ x / 24 := by
  calc
    _ ≤ e * ((k : ℝ) / 24) := mul_le_mul_of_nonneg_left hw he
    _ = ((k : ℝ) * e) / 24 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ht (by norm_num)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma rational_weight_66 :
    (∑ d ∈ (Icc (1 : ℕ) 66).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
      ((7 / 10 : ℚ) * (d.log2 : ℚ) + (d : ℚ) / (2 ^ d.log2) - 1) /
        (d.totient : ℚ)) ≤ (114 : ℚ) / 24 := by
  decide +kernel

private lemma cutoff_66 {n : ℕ} (hn : 0 < n) (hN : n ≤ 65536) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 66 := by
  apply cutoff_numeric (U := 16) hn hN (by decide)
  intro q hlo hhi
  interval_cases q <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma rational_weight_85 :
    (∑ d ∈ (Icc (1 : ℕ) 85).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
      ((7 / 10 : ℚ) * (d.log2 : ℚ) + (d : ℚ) / (2 ^ d.log2) - 1) /
        (d.totient : ℚ)) ≤ (132 : ℚ) / 24 := by
  decide +kernel

private lemma cutoff_85 {n : ℕ} (hn : 0 < n) (hN : n ≤ 131072) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 85 := by
  apply cutoff_numeric (U := 19) hn hN (by decide)
  intro q hlo hhi
  interval_cases q <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma rational_weight_109 :
    (∑ d ∈ (Icc (1 : ℕ) 109).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
      ((7 / 10 : ℚ) * (d.log2 : ℚ) + (d : ℚ) / (2 ^ d.log2) - 1) /
        (d.totient : ℚ)) ≤ (144 : ℚ) / 24 := by
  decide +kernel

private lemma cutoff_109 {n : ℕ} (hn : 0 < n) (hN : n ≤ 262144) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 109 := by
  apply cutoff_numeric (U := 22) hn hN (by decide)
  intro q hlo hhi
  interval_cases q <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma rational_weight_142 :
    (∑ d ∈ (Icc (1 : ℕ) 142).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
      ((7 / 10 : ℚ) * (d.log2 : ℚ) + (d : ℚ) / (2 ^ d.log2) - 1) /
        (d.totient : ℚ)) ≤ (162 : ℚ) / 24 := by
  decide +kernel

private lemma cutoff_142 {n : ℕ} (hn : 0 < n) (hN : n ≤ 524288) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 142 := by
  apply cutoff_numeric (U := 26) hn hN (by decide)
  intro q hlo hhi
  interval_cases q <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma rational_weight_183 :
    (∑ d ∈ (Icc (1 : ℕ) 183).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
      ((7 / 10 : ℚ) * (d.log2 : ℚ) + (d : ℚ) / (2 ^ d.log2) - 1) /
        (d.totient : ℚ)) ≤ (174 : ℚ) / 24 := by
  decide +kernel

private lemma cutoff_183 {n : ℕ} (hn : 0 < n) (hN : n ≤ 1048576) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 183 := by
  apply cutoff_numeric (U := 32) hn hN (by decide)
  intro q hlo hhi
  interval_cases q <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma rational_weight_237 :
    (∑ d ∈ (Icc (1 : ℕ) 237).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
      ((7 / 10 : ℚ) * (d.log2 : ℚ) + (d : ℚ) / (2 ^ d.log2) - 1) /
        (d.totient : ℚ)) ≤ (192 : ℚ) / 24 := by
  decide +kernel

private lemma cutoff_237 {n : ℕ} (hn : 0 < n) (hN : n ≤ 2097152) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 237 := by
  apply cutoff_numeric (U := 38) hn hN (by decide)
  intro q hlo hhi
  interval_cases q <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma rational_weight_289 :
    (∑ d ∈ (Icc (1 : ℕ) 289).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
      ((7 / 10 : ℚ) * (d.log2 : ℚ) + (d : ℚ) / (2 ^ d.log2) - 1) /
        (d.totient : ℚ)) ≤ (210 : ℚ) / 24 := by
  decide +kernel

private lemma cutoff_289 {n : ℕ} (hn : 0 < n) (hN : n ≤ 3594640) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 289 := by
  apply cutoff_numeric (U := 43) hn hN (by decide)
  intro q hlo hhi
  interval_cases q <;> decide

/-- Endpoint inequalities on consecutive, covering cells. The seven bands
have different budgets because the verified odd squarefree weights differ. -/
def H1 : Prop := ∀ a s k : ℕ, s ∣ a →
    ((49984 ≤ a ∧ a < 65536 ∧ s = 64 ∧ k = 114) ∨
     (65536 ≤ a ∧ a < 131072 ∧ s = 64 ∧ k = 132) ∨
     (131072 ≤ a ∧ a < 262144 ∧ s = 256 ∧ k = 144) ∨
     (262144 ≤ a ∧ a < 524288 ∧ s = 512 ∧ k = 162) ∨
     (524288 ≤ a ∧ a < 1048576 ∧ s = 2048 ∧ k = 174) ∨
     (1048576 ≤ a ∧ a < 2097152 ∧ s = 2048 ∧ k = 192) ∨
     (2097152 ≤ a ∧ a < 3594641 ∧ s = 8192 ∧ k = 210)) →
    (k : ℝ) * (((a + s : ℕ) : ℝ) - Chebyshev.theta (a : ℝ)) ≤ (a : ℝ) ∧
    (k : ℝ) * (Chebyshev.theta ((a + s : ℕ) : ℝ) - (a : ℝ)) ≤ (a : ℝ)

/-- Dusart, Estimates of some functions over primes without R.H.,
arXiv:1002.0442v1, Theorem 5.2 at k = 2, eta = 0.2. -/
def H2 : Prop := ∀ x : ℝ, 3594641 < x →
    |Chebyshev.theta x - x| ≤ x / (5 * (Real.log x) ^ 2)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 := by
  intro hmesh htail n hn he
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let w := ∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / (d.totient : ℝ)
  change |(∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) - (n : ℝ)| * w ≤ _
  rw [← theta_nat]
  have hn0 : 0 < n := by omega
  have hw₀ := abs_nonneg (Chebyshev.theta (n : ℝ) - (n : ℝ))
  by_cases h0 : n < 65536
  · apply budgeted_product (k := 114) hw₀
    · simpa only [w, D, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
        weight_finite (cutoff_66 hn0 (by omega)) he rational_weight_66
    · apply mesh_bridge (s := 64) (by decide)
      apply hmesh _ _ _ (dvd_mul_left _ _)
      exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  by_cases h1 : n < 131072
  · apply budgeted_product (k := 132) hw₀
    · simpa only [w, D, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
        weight_finite (cutoff_85 hn0 (by omega)) he rational_weight_85
    · apply mesh_bridge (s := 64) (by decide)
      apply hmesh _ _ _ (dvd_mul_left _ _)
      exact Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
  by_cases h2 : n < 262144
  · apply budgeted_product (k := 144) hw₀
    · simpa only [w, D, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
        weight_finite (cutoff_109 hn0 (by omega)) he rational_weight_109
    · apply mesh_bridge (s := 256) (by decide)
      apply hmesh _ _ _ (dvd_mul_left _ _)
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))
  by_cases h3 : n < 524288
  · apply budgeted_product (k := 162) hw₀
    · simpa only [w, D, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
        weight_finite (cutoff_142 hn0 (by omega)) he rational_weight_142
    · apply mesh_bridge (s := 512) (by decide)
      apply hmesh _ _ _ (dvd_mul_left _ _)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩)))
  by_cases h4 : n < 1048576
  · apply budgeted_product (k := 174) hw₀
    · simpa only [w, D, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
        weight_finite (cutoff_183 hn0 (by omega)) he rational_weight_183
    · apply mesh_bridge (s := 2048) (by decide)
      apply hmesh _ _ _ (dvd_mul_left _ _)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))))
  by_cases h5 : n < 2097152
  · apply budgeted_product (k := 192) hw₀
    · simpa only [w, D, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
        weight_finite (cutoff_237 hn0 (by omega)) he rational_weight_237
    · apply mesh_bridge (s := 2048) (by decide)
      apply hmesh _ _ _ (dvd_mul_left _ _)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩)))))
  by_cases h6 : n < 3594641
  · apply budgeted_product (k := 210) hw₀
    · simpa only [w, D, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
        weight_finite (cutoff_289 hn0 (by omega)) he rational_weight_289
    · apply mesh_bridge (s := 8192) (by decide)
      apply hmesh _ _ _ (dvd_mul_left _ _)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, rfl, rfl⟩))))))
  have hnEven := Nat.dvd_iff_mod_eq_zero.mp he.two_dvd
  have hnR : (3594641 : ℝ) < (n : ℝ) := by exact_mod_cast (show 3594641 < n by omega)
  have ht := htail (n : ℝ) hnR
  let L := Real.log (n : ℝ)
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) (log_n_ge_ten hn)
  have hwpos : 0 ≤ w := Finset.sum_nonneg fun d _ =>
    div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)) (by positivity)
  calc
    _ ≤ ((n : ℝ) / (5 * L ^ 2)) * ((9 / 50 : ℝ) * L ^ 2) :=
      mul_le_mul ht (tail_weight hn he) hwpos (by positivity)
    _ = (9 / 250 : ℝ) * (n : ℝ) := by field_simp; norm_num
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) n]

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1
