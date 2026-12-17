import OMAReductions.R_oeis_a332786_R1_H1_R2
import Mathlib

/-!
Proof of `oeis-a332786.R1.H1.R2.H1`: for every prime `p ≥ 5` and `i ≥ 1`,
`f (p^(i+1)) - f (p^i)` has `p`-adic valuation at least `6`, where
`f n = n * (-1 / n + ∑ j ∈ Icc 1 n, 2^(j-1) / j)`.
-/

/-! ### Section 1: `p`-adic valuation lower bound predicate `pValGe` -/

private def pValGe (p : ℕ) (k : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ k ≤ padicValRat p x

private lemma pValGe_zero (p : ℕ) (k : ℤ) : pValGe p k 0 := Or.inl rfl

private lemma pValGe_mono {p : ℕ} {k₁ k₂ : ℤ} {x : ℚ} (hk : k₁ ≤ k₂) (hx : pValGe p k₂ x) :
    pValGe p k₁ x :=
  hx.elim Or.inl (fun h => Or.inr (hk.trans h))

private lemma pValGe_neg {p : ℕ} {k : ℤ} {x : ℚ} (hx : pValGe p k x) : pValGe p k (-x) := by
  rcases hx with rfl | h
  · left; simp
  · right; rwa [padicValRat.neg]

private lemma pValGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : pValGe p k x) (hy : pValGe p k y) : pValGe p k (x + y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy))

private lemma pValGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : pValGe p k x) (hy : pValGe p k y) : pValGe p k (x - y) := by
  rw [sub_eq_add_neg]; exact pValGe_add hx (pValGe_neg hy)

private lemma pValGe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ) (k : ℤ)
    (hf : ∀ a ∈ s, pValGe p k (f a)) : pValGe p k (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pValGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pValGe_add (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma pValGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {x y : ℚ}
    (hx : pValGe p k₁ x) (hy : pValGe p k₂ y) : pValGe p (k₁ + k₂) (x * y) := by
  rcases hx with rfl | hx
  · left; simp
  rcases hy with rfl | hy
  · left; simp
  by_cases hx0 : x = 0
  · left; simp [hx0]
  by_cases hy0 : y = 0
  · left; simp [hy0]
  right
  rw [padicValRat.mul hx0 hy0]
  omega

private lemma pValGe_int_nonneg {p : ℕ} [Fact p.Prime] (n : ℤ) : pValGe p 0 (n : ℚ) := by
  by_cases hn : n = 0
  · left; simp [hn]
  · right
    rw [padicValRat.of_int]
    exact Int.natCast_nonneg _

private lemma pValGe_nat_nonneg {p : ℕ} [Fact p.Prime] (n : ℕ) : pValGe p 0 (n : ℚ) := by
  simpa using pValGe_int_nonneg (p := p) (n : ℤ)

private lemma pValGe_int_pow_dvd {p : ℕ} [Fact p.Prime] {k : ℕ} {n : ℤ}
    (hdvd : (p : ℤ) ^ k ∣ n) : pValGe p (k : ℤ) (n : ℚ) := by
  by_cases hn : n = 0
  · left; simp [hn]
  · right
    rw [padicValRat.of_int]
    exact_mod_cast (padicValInt_dvd_iff k n).mp hdvd |>.resolve_left hn

private lemma pValGe_pow_p {p : ℕ} [Fact p.Prime] (m : ℕ) :
    pValGe p (m : ℤ) ((p : ℚ) ^ m) := by
  have h : ((p : ℤ) ^ m : ℤ) ∣ ((p : ℤ) ^ m) := dvd_rfl
  simpa using pValGe_int_pow_dvd (p := p) h

private lemma pValGe_inv_coprime {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : ¬ p ∣ d) :
    pValGe p 0 ((d : ℚ)⁻¹) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero p)
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  right
  rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
  simp

private lemma pValGe_div_coprime {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ} {d : ℕ}
    (hd : ¬ p ∣ d) (hx : pValGe p k x) : pValGe p k (x / (d : ℚ)) := by
  rw [div_eq_mul_inv]
  simpa using pValGe_mul hx (pValGe_inv_coprime hd)

private lemma pValGe_cancel_coprime {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ} {d : ℕ}
    (hd : ¬ p ∣ d) (hx : pValGe p k ((d : ℚ) * x)) : pValGe p k x := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hd (dvd_zero p))
  have h1 := pValGe_div_coprime hd hx
  rwa [mul_div_cancel_left₀ _ hd0] at h1

private lemma pValGe_of_zmod_zero {p : ℕ} [Fact p.Prime] {n : ℤ} {d : ℕ}
    (hd : ¬ p ∣ d) (hz : ((n : ZMod p) = 0)) : pValGe p 1 ((n : ℚ) / (d : ℚ)) := by
  have hdvd : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hz
  exact pValGe_div_coprime hd (by simpa using pValGe_int_pow_dvd (p := p) (k := 1) (by simpa using hdvd))

/-! ### Section 2: Exact binomial identity for `f n` -/

private lemma choose_mul_eq (n k : ℕ) (hk : 1 ≤ k) :
    (k : ℚ) * (Nat.choose (n + 1) k : ℚ) = (n + 1 : ℚ) * (Nat.choose n (k - 1) : ℚ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hnat : (j + 1) * Nat.choose (n + 1) (j + 1) = (n + 1) * Nat.choose n j := by
    have := Nat.add_one_mul_choose_eq n j
    linarith
  have hcast : ((j + 1 : ℕ) : ℚ) * (Nat.choose (n + 1) (j + 1) : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.choose n j : ℚ) := by exact_mod_cast hnat
  simpa using hcast

private lemma sum_choose_odd (n : ℕ) :
    ∑ k ∈ (Finset.Icc 1 (n + 1)).filter (fun k => k % 2 = 1), (Nat.choose (n + 1) k : ℚ) =
      (2 : ℚ) ^ n := by
  have hplus : ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : ℚ) = (2 : ℚ) ^ (n + 1) := by
    have := add_pow (1 : ℚ) 1 (n + 1)
    norm_num at this
    simpa [Finset.sum_range_succ] using this.symm
  have hminus : ∑ k ∈ Finset.range (n + 2), (-1 : ℚ) ^ k * (Nat.choose (n + 1) k : ℚ) = 0 := by
    have := add_pow (-1 : ℚ) 1 (n + 1)
    simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at this
    exact this.symm
  have hdiff : ∑ k ∈ Finset.range (n + 2), (1 - (-1 : ℚ) ^ k) * (Nat.choose (n + 1) k : ℚ) =
      (2 : ℚ) ^ (n + 1) := by
    have : ∑ k ∈ Finset.range (n + 2), (1 - (-1 : ℚ) ^ k) * (Nat.choose (n + 1) k : ℚ) =
        (∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : ℚ)) -
        (∑ k ∈ Finset.range (n + 2), (-1 : ℚ) ^ k * (Nat.choose (n + 1) k : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [this, hplus, hminus, sub_zero]
  have hfilt : ∑ k ∈ Finset.range (n + 2), (1 - (-1 : ℚ) ^ k) * (Nat.choose (n + 1) k : ℚ) =
      2 * ∑ k ∈ (Finset.Icc 1 (n + 1)).filter (fun k => k % 2 = 1), (Nat.choose (n + 1) k : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 2)) (fun k => k % 2 = 1)]
    have hev : ∑ k ∈ (Finset.range (n + 2)).filter (fun k => ¬ k % 2 = 1),
        (1 - (-1 : ℚ) ^ k) * (Nat.choose (n + 1) k : ℚ) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      have h2 : Even k := Nat.even_iff.mpr (by omega)
      rw [h2.neg_one_pow]; ring
    rw [hev, add_zero]
    have hset : (Finset.range (n + 2)).filter (fun k => k % 2 = 1) =
        (Finset.Icc 1 (n + 1)).filter (fun k => k % 2 = 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hset]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter] at hk
    have h2 : Odd k := Nat.odd_iff.mpr hk.2
    rw [h2.neg_one_pow]; ring
  rw [hfilt] at hdiff
  have : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by ring
  linarith

private lemma sum_two_pow_div_eq (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (2 : ℚ) ^ (j - 1) / (j : ℚ) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 2 = 1), (Nat.choose n k : ℚ) / (k : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hsub : (∑ k ∈ (Finset.Icc 1 (n + 1)).filter (fun k => k % 2 = 1), (Nat.choose (n + 1) k : ℚ) / (k : ℚ)) -
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 2 = 1), (Nat.choose n k : ℚ) / (k : ℚ)) =
        (2 : ℚ) ^ n / (n + 1 : ℚ) := by
      have hterm : ∑ k ∈ (Finset.Icc 1 (n + 1)).filter (fun k => k % 2 = 1), (Nat.choose n k : ℚ) / (k : ℚ) =
          ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 2 = 1), (Nat.choose n k : ℚ) / (k : ℚ) := by
        rw [hIcc, Finset.filter_insert]
        split_ifs with hodd
        · rw [Finset.sum_insert (by simp [hnot]), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
          simp
        · rfl
      rw [← hterm, ← Finset.sum_sub_distrib]
      have hstep : ∀ k ∈ (Finset.Icc 1 (n + 1)).filter (fun k => k % 2 = 1),
          (Nat.choose (n + 1) k : ℚ) / (k : ℚ) - (Nat.choose n k : ℚ) / (k : ℚ) =
          (Nat.choose (n + 1) k : ℚ) / (n + 1 : ℚ) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn0 : (n + 1 : ℚ) ≠ 0 := by positivity
        have hpas : (Nat.choose (n + 1) k : ℚ) - (Nat.choose n k : ℚ) = (Nat.choose n (k - 1) : ℚ) := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have := Nat.choose_succ_succ n j
          push_cast [this]; ring
        rw [← sub_div, hpas]
        have hcm := choose_mul_eq n k hk.1.1
        field_simp [hk0, hn0]
        linarith
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_div, sum_choose_odd n]
    have hpow : (2 : ℚ) ^ (n + 1 - 1) / ((n + 1 : ℕ) : ℚ) = (2 : ℚ) ^ n / (n + 1 : ℚ) := by
      simp
    rw [← hIcc]
    linarith

private lemma f_odd_eq (n : ℕ) (hn1 : 1 ≤ n) (hodd : n % 2 = 1) :
    (n : ℚ) * ((-1 / (n : ℚ)) + ∑ j ∈ Finset.Icc 1 n, (2 : ℚ) ^ (j - 1) / (j : ℚ)) =
      ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => k % 2 = 1),
        (n : ℚ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2 := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_two_pow_div_eq n]
  have hsplit : (Finset.Icc 1 n).filter (fun k => k % 2 = 1) =
      insert n ((Finset.Icc 1 (n - 1)).filter (fun k => k % 2 = 1)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n ∉ (Finset.Icc 1 (n - 1)).filter (fun k => k % 2 = 1) := by
    simp; omega
  rw [hsplit, Finset.sum_insert hnot, Nat.choose_self, Nat.cast_one]
  have hcancel : (n : ℚ) * (-1 / (n : ℚ) + (1 / (n : ℚ) +
      ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => k % 2 = 1), (Nat.choose n k : ℚ) / (k : ℚ))) =
      ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => k % 2 = 1), (n : ℚ) * ((Nat.choose n k : ℚ) / (k : ℚ)) := by
    rw [← add_assoc, neg_div, neg_add_cancel, zero_add, Finset.mul_sum]
  rw [hcancel]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcm : (k : ℚ) * (Nat.choose n k : ℚ) = (n : ℚ) * (Nat.choose (n - 1) (k - 1) : ℚ) := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 := choose_mul_eq (n - 1) k hk.1.1
    rw [← h1] at h2
    have hcast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast h1.symm
    rwa [hcast] at h2
  have hstep : (n : ℚ) * ((Nat.choose n k : ℚ) / (k : ℚ)) =
      (n : ℚ) * ((k : ℚ) * (Nat.choose n k : ℚ)) / (k : ℚ) ^ 2 := by
    field_simp [hk0]
  rw [hstep, hcm]; ring

/-! ### Section 3: Wolstenholme congruences for `p ≥ 5` -/

private lemma sum_sq_range (n : ℕ) :
    6 * ∑ s ∈ Finset.range n, s ^ 2 = (n - 1) * n * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h3 : m + 1 + 1 - 1 = m + 1 := by omega
      have h4 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      rw [h1, h2, h3, h4]
      ring

private lemma sum_inv_sq_mod_p {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    pValGe p 1 (∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (s : ℚ) ^ 2) := by
  have hp : p.Prime := Fact.out
  let D : ℕ := (Nat.factorial (p - 1)) ^ 2
  have hD_ndvd : ¬ p ∣ D := by
    intro h
    have h1 : p ∣ Nat.factorial (p - 1) := hp.dvd_of_dvd_pow h
    have h2 := (hp.dvd_factorial).mp h1
    omega
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hD_ndvd (h ▸ dvd_zero p))
  -- Write `∑ 1/s^2 = N / D` with integer `N = ∑ (D / s^2)`
  have hsdvd : ∀ s ∈ Finset.Icc 1 (p - 1), s ^ 2 ∣ D := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    exact pow_dvd_pow_of_dvd (Nat.dvd_factorial hs.1 hs.2) 2
  let N : ℕ := ∑ s ∈ Finset.Icc 1 (p - 1), D / s ^ 2
  have hEq : ∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (s : ℚ) ^ 2 = (N : ℚ) / (D : ℚ) := by
    rw [eq_div_iff hD_ne, Finset.sum_mul]
    simp only [N, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((D / s ^ 2 : ℕ) : ℚ) * (s : ℚ) ^ 2 = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hsdvd s (Finset.mem_Icc.mpr hs))
    field_simp [hs0]
    linarith
  rw [hEq]
  -- Show `(N : ZMod p) = 0` via `∑_{s=1}^{p-1} s⁻² = ∑_{s=1}^{p-1} s² = 0` in `ZMod p`
  have hN_zero : ((N : ℤ) : ZMod p) = 0 := by
    have hD_zmod : (D : ZMod p) ≠ 0 := by
      intro h; exact hD_ndvd ((ZMod.natCast_eq_zero_iff D p).mp h)
    have hNz : (N : ZMod p) = (D : ZMod p) * ∑ s ∈ Finset.Icc 1 (p - 1), ((s : ZMod p) ^ 2)⁻¹ := by
      simp only [N, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs.1 (by omega)
      have hs_z : (s : ZMod p) ≠ 0 := by
        intro h; exact hs_ndvd ((ZMod.natCast_eq_zero_iff s p).mp h)
      have hmul : ((D / s ^ 2 : ℕ) : ZMod p) * (s : ZMod p) ^ 2 = (D : ZMod p) := by
        have hnat : D / s ^ 2 * s ^ 2 = D := Nat.div_mul_cancel (hsdvd s (Finset.mem_Icc.mpr hs))
        have hcast : ((D / s ^ 2 * s ^ 2 : ℕ) : ZMod p) = (D : ZMod p) := congrArg Nat.cast hnat
        simpa [Nat.cast_mul, Nat.cast_pow] using hcast
      rw [← hmul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs_z), mul_one]
    have hsum_sq0 : ∑ s ∈ Finset.range p, (s : ZMod p) ^ 2 = 0 := by
      have h6 := sum_sq_range p
      have h6_ndvd : ¬ p ∣ 6 := by
        intro h
        have hle := Nat.le_of_dvd (by decide) h
        have h56 : p = 5 ∨ p = 6 := by omega
        rcases h56 with rfl | rfl
        · norm_num at h
        · norm_num at hp
      have h6_z : (6 : ZMod p) ≠ 0 := by
        intro h; exact h6_ndvd ((ZMod.natCast_eq_zero_iff 6 p).mp h)
      have hmul6 : (6 : ZMod p) * ∑ s ∈ Finset.range p, (s : ZMod p) ^ 2 = 0 := by
        have hcast : ((6 * ∑ s ∈ Finset.range p, s ^ 2 : ℕ) : ZMod p) =
            (((p - 1) * p * (2 * p - 1) : ℕ) : ZMod p) := congrArg Nat.cast h6
        simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_mul] at hcast
        simpa using hcast
      exact (mul_eq_zero.mp hmul6).resolve_left h6_z
    have hsum_inv0 : ∑ s ∈ Finset.Icc 1 (p - 1), ((s : ZMod p) ^ 2)⁻¹ = 0 := by
      have hbij : ∑ s ∈ Finset.Icc 1 (p - 1), ((s : ZMod p) ^ 2)⁻¹ =
          ∑ x : (ZMod p)ˣ, ((x : ZMod p)⁻¹) ^ 2 := by
        symm
        refine Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p).val) ?_ ?_ ?_ ?_
        · intro x _
          rw [Finset.mem_Icc]
          have hne0 : (x : ZMod p) ≠ 0 := Units.ne_zero x
          have hpos : 0 < (x : ZMod p).val := Nat.pos_of_ne_zero (fun h => hne0 ((ZMod.val_eq_zero _).mp h))
          exact ⟨hpos, by have := ZMod.val_lt (x : ZMod p); omega⟩
        · intro x _ y _ hEq
          exact Units.ext (by rw [← ZMod.natCast_zmod_val (x : ZMod p), ← ZMod.natCast_zmod_val (y : ZMod p), hEq])
        · intro s hs
          rw [Finset.mem_Icc] at hs
          have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs.1 (by omega)
          have hs_z : (s : ZMod p) ≠ 0 := by intro h; exact hs_ndvd ((ZMod.natCast_eq_zero_iff s p).mp h)
          refine ⟨Units.mk0 (s : ZMod p) hs_z, Finset.mem_univ _, ?_⟩
          simp [ZMod.val_natCast_of_lt (show s < p by omega)]
        · intro x _
          rw [ZMod.natCast_zmod_val, inv_pow]
      have hinv_sum : ∑ x : (ZMod p)ˣ, ((x : ZMod p)⁻¹) ^ 2 = ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ 2 := by
        refine Fintype.sum_bijective (fun x : (ZMod p)ˣ => x⁻¹) (inv_involutive.bijective) _ _ ?_
        intro x; rw [Units.val_inv_eq_inv_val]
      have hall : ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ 2 = ∑ s ∈ Finset.range p, (s : ZMod p) ^ 2 := by
        have hIcc : ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ 2 = ∑ s ∈ Finset.Icc 1 (p - 1), (s : ZMod p) ^ 2 := by
          refine Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p).val) ?_ ?_ ?_ ?_
          · intro x _
            rw [Finset.mem_Icc]
            have hne0 : (x : ZMod p) ≠ 0 := Units.ne_zero x
            have hpos : 0 < (x : ZMod p).val := Nat.pos_of_ne_zero (fun h => hne0 ((ZMod.val_eq_zero _).mp h))
            exact ⟨hpos, by have := ZMod.val_lt (x : ZMod p); omega⟩
          · intro x _ y _ hEq
            exact Units.ext (by rw [← ZMod.natCast_zmod_val (x : ZMod p), ← ZMod.natCast_zmod_val (y : ZMod p), hEq])
          · intro s hs
            rw [Finset.mem_Icc] at hs
            have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs.1 (by omega)
            have hs_z : (s : ZMod p) ≠ 0 := by intro h; exact hs_ndvd ((ZMod.natCast_eq_zero_iff s p).mp h)
            refine ⟨Units.mk0 (s : ZMod p) hs_z, Finset.mem_univ _, ?_⟩
            simp [ZMod.val_natCast_of_lt (show s < p by omega)]
          · intro x _; rw [ZMod.natCast_zmod_val]
        rw [hIcc]
        have hrng : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
          ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrng, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by decide), zero_add]
      rw [hbij, hinv_sum, hall, hsum_sq0]
    rw [Int.cast_natCast, hNz, hsum_inv0, mul_zero]
  simpa using pValGe_of_zmod_zero hD_ndvd hN_zero

private lemma sum_inv_block_sq_mod_p {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (q : ℕ) :
    pValGe p 1 (∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2) := by
  have hp : p.Prime := Fact.out
  have hdiff : pValGe p 1 (∑ s ∈ Finset.Icc 1 (p - 1),
      ((1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2 - (1 : ℚ) / (s : ℚ) ^ 2)) := by
    apply pValGe_sum
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs.1 (by omega)
    have hpqs_ndvd : ¬ p ∣ (p * q + s) := by
      intro h; exact hs_ndvd ((Nat.dvd_add_right (dvd_mul_right p q)).mp h)
    have hden_ndvd : ¬ p ∣ ((p * q + s) ^ 2 * s ^ 2) := by
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact hpqs_ndvd (hp.dvd_of_dvd_pow h1)
      · exact hs_ndvd (hp.dvd_of_dvd_pow h2)
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpqs0 : ((p * q + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hEq : (1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2 - (1 : ℚ) / (s : ℚ) ^ 2 =
        (((-((p : ℤ) * (q : ℤ) * ((p : ℤ) * (q : ℤ) + 2 * (s : ℤ)))) : ℤ) : ℚ) /
          (((p * q + s) ^ 2 * s ^ 2 : ℕ) : ℚ) := by
      push_cast; field_simp [hs0, hpqs0]; ring
    rw [hEq]
    apply pValGe_div_coprime hden_ndvd
    apply pValGe_int_pow_dvd (k := 1)
    rw [pow_one]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) (q : ℤ)) _)
  have hadd := pValGe_add hdiff (sum_inv_sq_mod_p hp5)
  simpa [Finset.sum_sub_distrib] using hadd

private lemma sum_inv_block_mod_p2 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (q : ℕ) :
    pValGe p 2 (∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p * q + s : ℕ) : ℚ)) := by
  have hp : p.Prime := Fact.out
  have h2_ndvd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply pValGe_cancel_coprime h2_ndvd
  have hrefl : ∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p * q + s : ℕ) : ℚ) =
      ∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p * q + (p - s) : ℕ) : ℚ) := by
    refine Finset.sum_bij (fun s _ => p - s) ?_ ?_ ?_ (fun s hs => by
      rw [Finset.mem_Icc] at hs; congr 2; omega)
    · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
    · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨p - b, Finset.mem_Icc.mpr (by omega), by omega⟩
  have hpair : (2 : ℚ) * ∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p * q + s : ℕ) : ℚ) =
      (p : ℚ) * ((2 * q + 1 : ℕ) : ℚ) *
        ∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (((p * q + s) * (p * q + (p - s)) : ℕ) : ℚ) := by
    have h2s : (2 : ℚ) * ∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p * q + s : ℕ) : ℚ) =
        ∑ s ∈ Finset.Icc 1 (p - 1),
          ((1 : ℚ) / ((p * q + s : ℕ) : ℚ) + (1 : ℚ) / ((p * q + (p - s) : ℕ) : ℚ)) := by
      rw [two_mul, Finset.sum_add_distrib]
      conv_lhs => rhs; rw [hrefl]
    rw [h2s, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Icc] at hs
    have h1 : ((p * q + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((p * q + (p - s) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_nat : (p * q + s) + (p * q + (p - s)) = p * (2 * q + 1) := by
      have : s + (p - s) = p := by omega
      linarith
    have hsum_q : ((p * q + s : ℕ) : ℚ) + ((p * q + (p - s) : ℕ) : ℚ) =
        (p : ℚ) * ((2 * q + 1 : ℕ) : ℚ) := by exact_mod_cast hsum_nat
    push_cast at h1 h2 hsum_q ⊢
    field_simp [h1, h2]
    linarith
  rw [show ((2 : ℕ) : ℚ) = 2 by rfl, hpair]
  have hinner : pValGe p 1
      (∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (((p * q + s) * (p * q + (p - s)) : ℕ) : ℚ)) := by
    have hdiff : pValGe p 1 (∑ s ∈ Finset.Icc 1 (p - 1),
        ((1 : ℚ) / (((p * q + s) * (p * q + (p - s)) : ℕ) : ℚ) + (1 : ℚ) / (s : ℚ) ^ 2)) := by
      apply pValGe_sum
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs.1 (by omega)
      have hpqs_ndvd : ¬ p ∣ (p * q + s) := by
        intro h; exact hs_ndvd ((Nat.dvd_add_right (dvd_mul_right p q)).mp h)
      have hpqps_ndvd : ¬ p ∣ (p * q + (p - s)) := by
        intro h
        have h1 : p ∣ (p - s) := (Nat.dvd_add_right (dvd_mul_right p q)).mp h
        have h2 : p ∣ s := by
          have : (p - s) + s = p := by omega
          exact (Nat.dvd_add_right h1).mp (by rw [this])
        exact hs_ndvd h2
      have hden_ndvd : ¬ p ∣ ((p * q + s) * (p * q + (p - s)) * s ^ 2) := by
        intro h
        rcases hp.dvd_mul.mp h with h1 | h2
        · rcases hp.dvd_mul.mp h1 with ha | hb
          · exact hpqs_ndvd ha
          · exact hpqps_ndvd hb
        · exact hs_ndvd (hp.dvd_of_dvd_pow h2)
      have h1 : ((p * q + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((p * q + (p - s) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnum_nat : s ^ 2 + (p * q + s) * (p * q + (p - s)) = p * (p * q * (q + 1) + s) := by
        have hps : (p - s) + s = p := by omega
        zify [show s ≤ p by omega]
        ring
      have hEq : (1 : ℚ) / (((p * q + s) * (p * q + (p - s)) : ℕ) : ℚ) + (1 : ℚ) / (s : ℚ) ^ 2 =
          (((p * (p * q * (q + 1) + s) : ℕ) : ℤ) : ℚ) /
            (((p * q + s) * (p * q + (p - s)) * s ^ 2 : ℕ) : ℚ) := by
        have hnum_q : (s : ℚ) ^ 2 + ((p * q + s : ℕ) : ℚ) * ((p * q + (p - s) : ℕ) : ℚ) =
            ((p * (p * q * (q + 1) + s) : ℕ) : ℚ) := by exact_mod_cast hnum_nat
        push_cast at h1 h2 hnum_q ⊢
        field_simp [h1, h2, hs0]
        linarith
      rw [hEq]
      apply pValGe_div_coprime hden_ndvd
      apply pValGe_int_pow_dvd (k := 1)
      rw [pow_one]
      exact ⟨((p * q * (q + 1) + s : ℕ) : ℤ), by push_cast; ring⟩
    have hsub := pValGe_sub hdiff (sum_inv_sq_mod_p hp5)
    simpa [Finset.sum_add_distrib] using hsub
  have hp1 : pValGe p 1 ((p : ℚ) * ((2 * q + 1 : ℕ) : ℚ)) := by
    simpa using pValGe_mul (by simpa using pValGe_pow_p (p := p) 1) (pValGe_nat_nonneg (2 * q + 1))
  simpa using pValGe_mul hp1 hinner

/-! ### Section 4: Expansion of `∏ (1 - a * x s)` and block product congruence -/

private lemma prod_one_sub_approx {p : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (hp5 : 5 ≤ p) (S : Finset α) (x : α → ℚ) (a : ℚ) (k : ℕ)
    (ha : pValGe p (k : ℤ) a) (hx : ∀ s ∈ S, pValGe p 0 (x s)) :
    pValGe p (3 * (k : ℤ))
      ((∏ s ∈ S, (1 - a * x s)) -
        (1 - a * (∑ s ∈ S, x s) +
          a ^ 2 * (((∑ s ∈ S, x s) ^ 2 - ∑ s ∈ S, (x s) ^ 2) / 2))) := by
  have h2_ndvd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  induction S using Finset.induction_on with
  | empty => simp [pValGe_zero]
  | insert s₀ S hs₀ ih =>
    have hx₀ : pValGe p 0 (x s₀) := hx s₀ (Finset.mem_insert_self s₀ S)
    have hxS : ∀ s ∈ S, pValGe p 0 (x s) := fun s hs => hx s (Finset.mem_insert_of_mem hs)
    have hR := ih hxS
    let e₁ := ∑ s ∈ S, x s
    let e₂ := ((∑ s ∈ S, x s) ^ 2 - ∑ s ∈ S, (x s) ^ 2) / 2
    let R := (∏ s ∈ S, (1 - a * x s)) - (1 - a * e₁ + a ^ 2 * e₂)
    have hprod_eq : ∏ s ∈ S, (1 - a * x s) = 1 - a * e₁ + a ^ 2 * e₂ + R := by ring
    have he₁_val : pValGe p 0 e₁ := pValGe_sum S x 0 hxS
    have he₂_val : pValGe p 0 e₂ := by
      dsimp [e₂]
      apply pValGe_div_coprime (d := 2) h2_ndvd
      refine pValGe_sub (by simpa [sq] using pValGe_mul he₁_val he₁_val)
        (pValGe_sum S (fun s => (x s) ^ 2) 0 (fun s hs => by
          simpa [sq] using pValGe_mul (hxS s hs) (hxS s hs)))
    have h1ax_val : pValGe p 0 (1 - a * x s₀) := by
      refine pValGe_sub (by simpa using pValGe_nat_nonneg (p := p) 1) ?_
      have := pValGe_mul (pValGe_mono (Int.natCast_nonneg k) ha) hx₀
      simpa using this
    have halg : (∏ s ∈ insert s₀ S, (1 - a * x s)) -
        (1 - a * (∑ s ∈ insert s₀ S, x s) +
          a ^ 2 * (((∑ s ∈ insert s₀ S, x s) ^ 2 - ∑ s ∈ insert s₀ S, (x s) ^ 2) / 2)) =
        (1 - a * x s₀) * R - a ^ 3 * (x s₀ * e₂) := by
      rw [Finset.prod_insert hs₀, Finset.sum_insert hs₀, Finset.sum_insert hs₀, hprod_eq]
      dsimp only [e₁, e₂]
      ring
    rw [halg]
    refine pValGe_sub (by simpa using pValGe_mul h1ax_val hR) ?_
    have ha3 : pValGe p (3 * (k : ℤ)) (a ^ 3) := by
      have h2 := pValGe_mul ha ha
      have h3 := pValGe_mul h2 ha
      have hpow : a * a * a = a ^ 3 := by ring
      have hk3 : (k : ℤ) + (k : ℤ) + (k : ℤ) = 3 * (k : ℤ) := by ring
      rwa [hpow, hk3] at h3
    simpa using pValGe_mul ha3 (pValGe_mul hx₀ he₂_val)

private lemma prod_block_congr {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (i q : ℕ) (hi : 1 ≤ i) :
    pValGe p ((i : ℤ) + 3)
      ((∏ s ∈ Finset.Icc 1 (p - 1), (1 - (p : ℚ) ^ (i + 1) / ((p * q + s : ℕ) : ℚ))) - 1) := by
  have hp : p.Prime := Fact.out
  have h2_ndvd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  let x (s : ℕ) : ℚ := (1 : ℚ) / ((p * q + s : ℕ) : ℚ)
  let a : ℚ := (p : ℚ) ^ (i + 1)
  have hx0 : ∀ s ∈ Finset.Icc 1 (p - 1), pValGe p 0 (x s) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs.1 (by omega)
    have hpqs_ndvd : ¬ p ∣ (p * q + s) := by
      intro h; exact hs_ndvd ((Nat.dvd_add_right (dvd_mul_right p q)).mp h)
    exact pValGe_div_coprime hpqs_ndvd (by simpa using pValGe_nat_nonneg (p := p) 1)
  have ha : pValGe p ((i + 1 : ℕ) : ℤ) a := pValGe_pow_p (i + 1)
  have hR := prod_one_sub_approx hp5 (Finset.Icc 1 (p - 1)) x a (i + 1) ha hx0
  have hR' : pValGe p ((i : ℤ) + 3)
      ((∏ s ∈ Finset.Icc 1 (p - 1), (1 - a * x s)) -
        (1 - a * (∑ s ∈ Finset.Icc 1 (p - 1), x s) +
          a ^ 2 * (((∑ s ∈ Finset.Icc 1 (p - 1), x s) ^ 2 -
            ∑ s ∈ Finset.Icc 1 (p - 1), (x s) ^ 2) / 2))) :=
    pValGe_mono (by omega) hR
  have he1 : pValGe p 2 (∑ s ∈ Finset.Icc 1 (p - 1), x s) := sum_inv_block_mod_p2 hp5 q
  have hsq : pValGe p 1 (∑ s ∈ Finset.Icc 1 (p - 1), (x s) ^ 2) := by
    simpa [x, one_div, inv_pow] using sum_inv_block_sq_mod_p hp5 q
  have he2 : pValGe p 1 (((∑ s ∈ Finset.Icc 1 (p - 1), x s) ^ 2 -
      ∑ s ∈ Finset.Icc 1 (p - 1), (x s) ^ 2) / 2) := by
    apply pValGe_div_coprime (d := 2) h2_ndvd
    have he1sq : pValGe p 4 ((∑ s ∈ Finset.Icc 1 (p - 1), x s) ^ 2) := by
      simpa [sq] using pValGe_mul he1 he1
    exact pValGe_sub (pValGe_mono (by omega) he1sq) hsq
  have ht1 : pValGe p ((i : ℤ) + 3) (-a * (∑ s ∈ Finset.Icc 1 (p - 1), x s)) := by
    have := pValGe_mul (pValGe_neg ha) he1
    exact pValGe_mono (by omega) this
  have ht2 : pValGe p ((i : ℤ) + 3)
      (a ^ 2 * (((∑ s ∈ Finset.Icc 1 (p - 1), x s) ^ 2 -
        ∑ s ∈ Finset.Icc 1 (p - 1), (x s) ^ 2) / 2)) := by
    have ha2 : pValGe p (2 * ((i + 1 : ℕ) : ℤ)) (a ^ 2) := by
      have := pValGe_mul ha ha
      have hsq' : a * a = a ^ 2 := by ring
      have hk2 : ((i + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) = 2 * ((i + 1 : ℕ) : ℤ) := by ring
      rwa [hsq', hk2] at this
    exact pValGe_mono (by omega) (pValGe_mul ha2 he2)
  have hprod_eq : (∏ s ∈ Finset.Icc 1 (p - 1), (1 - (p : ℚ) ^ (i + 1) / ((p * q + s : ℕ) : ℚ))) - 1 =
      ((∏ s ∈ Finset.Icc 1 (p - 1), (1 - a * x s)) -
        (1 - a * (∑ s ∈ Finset.Icc 1 (p - 1), x s) +
          a ^ 2 * (((∑ s ∈ Finset.Icc 1 (p - 1), x s) ^ 2 -
            ∑ s ∈ Finset.Icc 1 (p - 1), (x s) ^ 2) / 2))) +
      (-a * (∑ s ∈ Finset.Icc 1 (p - 1), x s)) +
      a ^ 2 * (((∑ s ∈ Finset.Icc 1 (p - 1), x s) ^ 2 -
        ∑ s ∈ Finset.Icc 1 (p - 1), (x s) ^ 2) / 2) := by
    have hax : ∀ s, (1 - (p : ℚ) ^ (i + 1) / ((p * q + s : ℕ) : ℚ)) = 1 - a * x s := by
      intro s; dsimp [a, x]; ring
    simp_rw [hax]; ring
  rw [hprod_eq]
  exact pValGe_add (pValGe_add hR' ht1) ht2

/-! ### Section 5: Binomial product identities and `S_div` bound -/

private lemma choose_pred_eq_prod (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.choose (n - 1) (k - 1) : ℚ) =
      ∏ r ∈ Finset.Icc 1 (k - 1), ((n : ℚ) - (r : ℚ)) / (r : ℚ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction j with
  | zero => simp
  | succ j ih =>
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
    rw [hIcc, Finset.prod_insert hnot, ← ih (by omega) (by omega)]
    have hnat : (j + 1) * Nat.choose (n - 1) (j + 1) = (n - 1 - j) * Nat.choose (n - 1) j := by
      have := Nat.choose_succ_right_eq (n - 1) j
      linarith
    have hcast : ((j + 1 : ℕ) : ℚ) * (Nat.choose (n - 1) (j + 1) : ℚ) =
        ((n - 1 - j : ℕ) : ℚ) * (Nat.choose (n - 1) j : ℚ) := by exact_mod_cast hnat
    have hj0 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hsub : ((n - 1 - j : ℕ) : ℚ) = (n : ℚ) - ((j + 1 : ℕ) : ℚ) := by
      have : n - 1 - j + (j + 1) = n := by omega
      have hq : ((n - 1 - j : ℕ) : ℚ) + ((j + 1 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast this
      linarith
    rw [hsub] at hcast
    field_simp [hj0]
    linarith

private lemma choose_mul_p_ratio {p i m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm1 : 1 ≤ m) (hmp : m ≤ p ^ i) :
    (Nat.choose (p ^ (i + 1) - 1) (p * m - 1) : ℚ) =
      (Nat.choose (p ^ i - 1) (m - 1) : ℚ) *
      ∏ q ∈ Finset.range m, ∏ s ∈ Finset.Icc 1 (p - 1),
        (1 - (p : ℚ) ^ (i + 1) / ((p * q + s : ℕ) : ℚ)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpm1 : 1 ≤ p * m := Nat.mul_pos (by omega) (by omega)
  have hpm_le : p * m ≤ p ^ (i + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_left p hmp
  rw [choose_pred_eq_prod (p ^ (i + 1)) (p * m) hpm1 hpm_le,
      choose_pred_eq_prod (p ^ i) m hm1 hmp]
  -- Split `Icc 1 (p*m - 1)` into multiples of `p` and non-multiples of `p`
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * m - 1)) (fun r => p ∣ r)]
  congr 1
  · symm
    refine Finset.prod_bij (fun a _ => p * a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right p a⟩
      have : p * a + p ≤ p * m := by
        have ham : a + 1 ≤ m := by omega
        calc p * a + p = p * (a + 1) := by ring
          _ ≤ p * m := Nat.mul_le_mul_left p ham
      omega
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      rcases hr.2 with ⟨a, rfl⟩
      refine ⟨a, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra h
        have ha0 : a = 0 := by omega
        rw [ha0, mul_zero] at hr; omega
      · by_contra h
        have hma : m ≤ a := by omega
        have : p * m ≤ p * a := Nat.mul_le_mul_left p hma; omega
    · intro a ha
      rw [Finset.mem_Icc] at ha
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast [pow_succ']
      field_simp [hp0, ha0]
  · -- Non-multiples `r = p * q + s`, `q < m`, `1 ≤ s ≤ p - 1`
    have hbij : ∏ r ∈ (Finset.Icc 1 (p * m - 1)).filter (fun r => ¬ p ∣ r),
          (((p ^ (i + 1) : ℕ) : ℚ) - (r : ℚ)) / (r : ℚ) =
        ∏ q ∈ Finset.range m, ∏ s ∈ Finset.Icc 1 (p - 1),
          (((p ^ (i + 1) : ℕ) : ℚ) - ((p * q + s : ℕ) : ℚ)) / ((p * q + s : ℕ) : ℚ) := by
      rw [← Finset.prod_product']
      symm
      refine Finset.prod_bij (fun qs _ => p * qs.1 + qs.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨q, s⟩ hqs
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hqs
        rw [Finset.mem_filter, Finset.mem_Icc]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have : p * q + p ≤ p * m := by nlinarith
          omega
        · intro h
          have h1 : p ∣ s := (Nat.dvd_add_right (dvd_mul_right p q)).mp h
          exact Nat.not_dvd_of_pos_of_lt hqs.2.1 (by omega) h1
      · rintro ⟨q₁, s₁⟩ h₁ ⟨q₂, s₂⟩ h₂ hEq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
        dsimp only at hEq
        have hq : q₁ = q₂ := by
          have hdiv1 : (p * q₁ + s₁) / p = q₁ := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          have hdiv2 : (p * q₂ + s₂) / p = q₂ := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          rw [← hdiv1, ← hdiv2, hEq]
        subst hq
        exact Prod.ext rfl (by omega)
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr
        have hmod_ne : r % p ≠ 0 := fun h => hr.2 (Nat.dvd_of_mod_eq_zero h)
        have hmod_lt : r % p < p := Nat.mod_lt r (by omega)
        refine ⟨(r / p, r % p), ?_, Nat.div_add_mod r p⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        refine ⟨?_, by omega, by omega⟩
        have hlt : r < p * m := by omega
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hlt)
    rw [hbij]
    apply Finset.prod_congr rfl
    intro q _
    have hneg : ∀ s ∈ Finset.Icc 1 (p - 1),
        (((p ^ (i + 1) : ℕ) : ℚ) - ((p * q + s : ℕ) : ℚ)) / ((p * q + s : ℕ) : ℚ) =
        (-1 : ℚ) * (1 - (p : ℚ) ^ (i + 1) / ((p * q + s : ℕ) : ℚ)) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hne : ((p * q + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at hne ⊢
      field_simp [hne]
      ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Finset.Icc 1 (p - 1)).card = p - 1 := by simp
    have hev : Even (p - 1) := by
      have hodd := hp.odd_of_ne_two (by omega)
      rcases hodd with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    rw [hcard, hev.neg_one_pow, one_mul]

private lemma prod_sub_one_pValGe {p : ℕ} [Fact p.Prime] {ι : Type*} (S : Finset ι)
    (g : ι → ℚ) {k : ℤ} (hk : 0 ≤ k) (hg : ∀ a ∈ S, pValGe p k (g a - 1)) :
    pValGe p k ((∏ a ∈ S, g a) - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pValGe_zero]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hg a (Finset.mem_insert_self a S)
    have h2 := ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))
    have hga : pValGe p 0 (g a) := by
      have : g a = (g a - 1) + 1 := by ring
      rw [this]
      exact pValGe_add (pValGe_mono hk h1) (by simpa using pValGe_nat_nonneg (p := p) 1)
    have halg : g a * (∏ b ∈ S, g b) - 1 = g a * ((∏ b ∈ S, g b) - 1) + (g a - 1) := by ring
    rw [halg]
    exact pValGe_add (by simpa using pValGe_mul hga h2) h1

/-! ### Section 6: `S_cop` bound for `i = 1` -/

private lemma sum_inv_sq_p2_mod_p2 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    pValGe p 2 (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => ¬ p ∣ k), (1 : ℚ) / (k : ℚ) ^ 2) := by
  have hp : p.Prime := Fact.out
  have hbij : ∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => ¬ p ∣ k), (1 : ℚ) / (k : ℚ) ^ 2 =
      ∑ q ∈ Finset.range p, ∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2 := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun qs _ => p * qs.1 + qs.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨q, s⟩ hqs
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hqs
      rw [Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have : p * q + p ≤ p ^ 2 := by nlinarith
        omega
      · intro h
        exact Nat.not_dvd_of_pos_of_lt hqs.2.1 (by omega) ((Nat.dvd_add_right (dvd_mul_right p q)).mp h)
    · rintro ⟨q₁, s₁⟩ h₁ ⟨q₂, s₂⟩ h₂ hEq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
      dsimp only at hEq
      have hq : q₁ = q₂ := by
        have h1 : (p * q₁ + s₁) / p = q₁ := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have h2 : (p * q₂ + s₂) / p = q₂ := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        rw [← h1, ← h2, hEq]
      subst hq
      exact Prod.ext rfl (by omega)
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hmod_ne : k % p ≠ 0 := fun h => hk.2 (Nat.dvd_of_mod_eq_zero h)
      have hmod_lt : k % p < p := Nat.mod_lt k (by omega)
      refine ⟨(k / p, k % p), ?_, Nat.div_add_mod k p⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨?_, by omega, by omega⟩
      have hlt : k < p * p := by rw [← sq]; omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
  rw [hbij, Finset.sum_comm]
  -- For each `s ∈ Icc 1 (p - 1)`, compare `∑_q 1/(p*q+s)^2` with `p/s^2 - 2*p*(∑_q q)/s^3`
  have hmain : pValGe p 2 (∑ s ∈ Finset.Icc 1 (p - 1),
      ((∑ q ∈ Finset.range p, (1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2) -
        ((p : ℚ) / (s : ℚ) ^ 2 - (p : ℚ) ^ 2 * ((p - 1 : ℕ) : ℚ) / (s : ℚ) ^ 3))) := by
    apply pValGe_sum
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs.1 (by omega)
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_q : ∑ q ∈ Finset.range p, (q : ℚ) = (p : ℚ) * ((p - 1 : ℕ) : ℚ) / 2 := by
      have hnat : 2 * ∑ q ∈ Finset.range p, q = p * (p - 1) := by
        have := Finset.sum_range_id_mul_two p
        linarith
      have hcast : ((2 * ∑ q ∈ Finset.range p, q : ℕ) : ℚ) = ((p * (p - 1) : ℕ) : ℚ) :=
        congrArg Nat.cast hnat
      push_cast at hcast
      linarith
    have hrewrite : (∑ q ∈ Finset.range p, (1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2) -
        ((p : ℚ) / (s : ℚ) ^ 2 - (p : ℚ) ^ 2 * ((p - 1 : ℕ) : ℚ) / (s : ℚ) ^ 3) =
        ∑ q ∈ Finset.range p, ((1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2 -
          ((1 : ℚ) / (s : ℚ) ^ 2 - 2 * (p : ℚ) * (q : ℚ) / (s : ℚ) ^ 3)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one_div]
      have : ∑ q ∈ Finset.range p, 2 * (p : ℚ) * (q : ℚ) / (s : ℚ) ^ 3 =
          (2 * (p : ℚ) / (s : ℚ) ^ 3) * ∑ q ∈ Finset.range p, (q : ℚ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
      rw [this, hsum_q]; ring
    rw [hrewrite]
    apply pValGe_sum
    intro q _
    have hpqs_ndvd : ¬ p ∣ (p * q + s) := by
      intro h; exact hs_ndvd ((Nat.dvd_add_right (dvd_mul_right p q)).mp h)
    have hden_ndvd : ¬ p ∣ ((p * q + s) ^ 2 * s ^ 3) := by
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact hpqs_ndvd (hp.dvd_of_dvd_pow h1)
      · exact hs_ndvd (hp.dvd_of_dvd_pow h2)
    have hpqs0 : ((p * q + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hEq : (1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2 -
        ((1 : ℚ) / (s : ℚ) ^ 2 - 2 * (p : ℚ) * (q : ℚ) / (s : ℚ) ^ 3) =
        ((((p : ℤ) ^ 2 * ((q : ℤ) ^ 2 * (3 * (s : ℤ) + 2 * (p : ℤ) * (q : ℤ)))) : ℤ) : ℚ) /
          (((p * q + s) ^ 2 * s ^ 3 : ℕ) : ℚ) := by
      push_cast; field_simp [hs0, hpqs0]; ring
    rw [hEq]
    apply pValGe_div_coprime hden_ndvd
    exact pValGe_int_pow_dvd (k := 2) (dvd_mul_right ((p : ℤ) ^ 2) _)
  have h1 : pValGe p 2 (∑ s ∈ Finset.Icc 1 (p - 1), (p : ℚ) / (s : ℚ) ^ 2) := by
    have : ∑ s ∈ Finset.Icc 1 (p - 1), (p : ℚ) / (s : ℚ) ^ 2 =
        (p : ℚ) * ∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (s : ℚ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    rw [this]
    have hp1 : pValGe p 1 (p : ℚ) := by simpa using pValGe_pow_p (p := p) 1
    exact pValGe_mono (by omega) (pValGe_mul hp1 (sum_inv_sq_mod_p hp5))
  have h2 : pValGe p 2 (∑ s ∈ Finset.Icc 1 (p - 1), (p : ℚ) ^ 2 * ((p - 1 : ℕ) : ℚ) / (s : ℚ) ^ 3) := by
    apply pValGe_sum
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hs3 : ¬ p ∣ s ^ 3 := fun h => Nat.not_dvd_of_pos_of_lt hs.1 (by omega) (hp.dvd_of_dvd_pow h)
    have hEq : (p : ℚ) ^ 2 * ((p - 1 : ℕ) : ℚ) / (s : ℚ) ^ 3 =
        ((p : ℚ) ^ 2 * ((p - 1 : ℕ) : ℚ)) / ((s ^ 3 : ℕ) : ℚ) := by push_cast; rfl
    rw [hEq]
    exact pValGe_div_coprime hs3 (by simpa using pValGe_mul (pValGe_pow_p (p := p) 2) (pValGe_nat_nonneg (p - 1)))
  have hres := pValGe_add hmain (pValGe_sub h1 h2)
  simpa [Finset.sum_sub_distrib] using hres

private lemma sum_inv_sq_p2_odd_mod_p2 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    pValGe p 2 (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k),
      (1 : ℚ) / (k : ℚ) ^ 2) := by
  have hp : p.Prime := Fact.out
  have h2_ndvd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h8_ndvd : ¬ p ∣ 8 := by
    intro h; exact h2_ndvd (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h))
  let S_all := (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => ¬ p ∣ k)
  let S_odd := (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k)
  let S_even := (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 0 ∧ ¬ p ∣ k)
  have hsplit : ∑ k ∈ S_all, (1 : ℚ) / (k : ℚ) ^ 2 =
      (∑ k ∈ S_odd, (1 : ℚ) / (k : ℚ) ^ 2) + (∑ k ∈ S_even, (1 : ℚ) / (k : ℚ) ^ 2) := by
    have hdisj : Disjoint S_odd S_even := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hunion : S_all = S_odd ∪ S_even := by
      ext k; simp only [S_all, S_odd, S_even, Finset.mem_union, Finset.mem_filter]
      by_cases h : k % 2 = 1
      · simp [h]
      · simp [show k % 2 = 0 by omega]
    rw [hunion, Finset.sum_union hdisj]
  -- Show `8 * ∑_{S_even} 1/k^2 ≡ ∑_{S_all} 1/k^2 (mod p^2)`
  let half : ℕ := (p ^ 2 - 1) / 2
  have h2half : 2 * half = p ^ 2 - 1 := by
    have hodd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
    rcases hodd with ⟨t, ht⟩; omega
  have heven_half : ∑ k ∈ S_even, (1 : ℚ) / (k : ℚ) ^ 2 =
      (1 / 4 : ℚ) * ∑ m ∈ (Finset.Icc 1 half).filter (fun m => ¬ p ∣ m), (1 : ℚ) / (m : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      intro h; rcases hp.dvd_mul.mp h with h2 | hm'
      · exact h2_ndvd h2
      · exact hm.2 hm'
    · intro a _ b _ h; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨k / 2, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro h; exact hk.2.2 (h.trans ⟨2, by omega⟩)
    · intro m _; push_cast; ring
  have hhalf_symm : pValGe p 2
      ((2 : ℚ) * (∑ m ∈ (Finset.Icc 1 half).filter (fun m => ¬ p ∣ m), (1 : ℚ) / (m : ℚ) ^ 2) -
        (∑ k ∈ S_all, (1 : ℚ) / (k : ℚ) ^ 2)) := by
    let S_lo := (Finset.Icc 1 half).filter (fun m => ¬ p ∣ m)
    let S_hi := (Finset.Icc (half + 1) (p ^ 2 - 1)).filter (fun m => ¬ p ∣ m)
    have hpart : S_all = S_lo ∪ S_hi := by
      ext k; simp only [S_all, S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    have hhi_eq : ∑ k ∈ S_hi, (1 : ℚ) / (k : ℚ) ^ 2 =
        ∑ m ∈ S_lo, (1 : ℚ) / ((p ^ 2 - m : ℕ) : ℚ) ^ 2 := by
      symm
      refine Finset.sum_bij (fun m _ => p ^ 2 - m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro h
        have h1 : p ∣ (p ^ 2 - m) + m := by
          rw [Nat.sub_add_cancel (by omega)]; exact dvd_pow_self p (by decide)
        exact hm.2 ((Nat.dvd_add_right h).mp h1)
      · intro a ha b hb h
        rw [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨p ^ 2 - k, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro h
        have h1 : p ∣ (p ^ 2 - k) + k := by
          rw [Nat.sub_add_cancel (by omega)]; exact dvd_pow_self p (by decide)
        exact hk.2 ((Nat.dvd_add_right h).mp h1)
    rw [hpart, Finset.sum_union hdisj, hhi_eq]
    have hdiff_eq : (2 : ℚ) * (∑ m ∈ S_lo, (1 : ℚ) / (m : ℚ) ^ 2) -
        ((∑ m ∈ S_lo, (1 : ℚ) / (m : ℚ) ^ 2) + ∑ m ∈ S_lo, (1 : ℚ) / ((p ^ 2 - m : ℕ) : ℚ) ^ 2) =
        ∑ m ∈ S_lo, ((1 : ℚ) / (m : ℚ) ^ 2 - (1 : ℚ) / ((p ^ 2 - m : ℕ) : ℚ) ^ 2) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdiff_eq]
    apply pValGe_sum
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hm_ndvd : ¬ p ∣ m := hm.2
    have hpm_ndvd : ¬ p ∣ (p ^ 2 - m) := by
      intro h
      have h1 : p ∣ (p ^ 2 - m) + m := by
        rw [Nat.sub_add_cancel (by omega)]; exact dvd_pow_self p (by decide)
      exact hm_ndvd ((Nat.dvd_add_right h).mp h1)
    have hden_ndvd : ¬ p ∣ (m ^ 2 * (p ^ 2 - m) ^ 2) := by
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact hm_ndvd (hp.dvd_of_dvd_pow h1)
      · exact hpm_ndvd (hp.dvd_of_dvd_pow h2)
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpm0 : ((p ^ 2 - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast_sub : ((p ^ 2 - m : ℕ) : ℚ) = (p : ℚ) ^ 2 - (m : ℚ) := by
      have : (p ^ 2 - m) + m = p ^ 2 := by omega
      have hq : ((p ^ 2 - m : ℕ) : ℚ) + (m : ℚ) = (p : ℚ) ^ 2 := by exact_mod_cast this
      linarith
    have hEq : (1 : ℚ) / (m : ℚ) ^ 2 - (1 : ℚ) / ((p ^ 2 - m : ℕ) : ℚ) ^ 2 =
        ((((p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - 2 * (m : ℤ))) : ℤ) : ℚ) /
          ((m ^ 2 * (p ^ 2 - m) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [hcast_sub] at hpm0 ⊢; field_simp [hm0, hpm0]; ring
    rw [hEq]
    apply pValGe_div_coprime hden_ndvd
    exact pValGe_int_pow_dvd (k := 2) (dvd_mul_right ((p : ℤ) ^ 2) _)
  have hH := sum_inv_sq_p2_mod_p2 hp5
  have h2lo : pValGe p 2 ((2 : ℚ) * ∑ m ∈ (Finset.Icc 1 half).filter (fun m => ¬ p ∣ m), (1 : ℚ) / (m : ℚ) ^ 2) := by
    have := pValGe_add hhalf_symm hH
    dsimp only [S_all] at this
    simpa using this
  have h8even : pValGe p 2 ((8 : ℚ) * ∑ k ∈ S_even, (1 : ℚ) / (k : ℚ) ^ 2) := by
    rw [heven_half]
    have : (8 : ℚ) * ((1 / 4 : ℚ) * ∑ m ∈ (Finset.Icc 1 half).filter (fun m => ¬ p ∣ m), (1 : ℚ) / (m : ℚ) ^ 2) =
        (2 : ℚ) * ∑ m ∈ (Finset.Icc 1 half).filter (fun m => ¬ p ∣ m), (1 : ℚ) / (m : ℚ) ^ 2 := by ring
    rwa [this]
  have heven : pValGe p 2 (∑ k ∈ S_even, (1 : ℚ) / (k : ℚ) ^ 2) :=
    pValGe_cancel_coprime h8_ndvd (by simpa using h8even)
  have hodd_eq : ∑ k ∈ S_odd, (1 : ℚ) / (k : ℚ) ^ 2 =
      (∑ k ∈ S_all, (1 : ℚ) / (k : ℚ) ^ 2) - ∑ k ∈ S_even, (1 : ℚ) / (k : ℚ) ^ 2 := by linarith
  rw [show ∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k), (1 : ℚ) / (k : ℚ) ^ 2 =
      ∑ k ∈ S_odd, (1 : ℚ) / (k : ℚ) ^ 2 from rfl, hodd_eq]
  exact pValGe_sub hH heven

private lemma choose_p2_congr {p q s : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hq : q < p) (hs1 : 1 ≤ s) (hsp : s < p) (hodd : (p * q + s) % 2 = 1) :
    pValGe p 2 ((Nat.choose (p ^ 2 - 1) (p * q + s - 1) : ℚ) -
      (1 - (p : ℚ) * ∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ))) := by
  have hp : p.Prime := Fact.out
  have hk1 : 1 ≤ p * q + s := by omega
  have hkle : p * q + s ≤ p ^ 2 := by nlinarith
  rw [choose_pred_eq_prod (p ^ 2) (p * q + s) hk1 hkle]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * q + s - 1)) (fun r => p ∣ r)]
  -- Factor 1: multiples of `p` (`r = p * a`, `1 ≤ a ≤ q`)
  have hmul_part : ∏ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => p ∣ r),
      (((p ^ 2 : ℕ) : ℚ) - (r : ℚ)) / (r : ℚ) =
      (-1 : ℚ) ^ q * ∏ a ∈ Finset.Icc 1 q, (1 - (p : ℚ) / (a : ℚ)) := by
    have hbij : ∏ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => p ∣ r),
        (((p ^ 2 : ℕ) : ℚ) - (r : ℚ)) / (r : ℚ) =
        ∏ a ∈ Finset.Icc 1 q, (-1 : ℚ) * (1 - (p : ℚ) / (a : ℚ)) := by
      symm
      refine Finset.prod_bij (fun a _ => p * a) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_Icc] at ha
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hpa : p * a ≤ p * q := Nat.mul_le_mul_left p ha.2
        exact ⟨⟨by nlinarith, by omega⟩, dvd_mul_right p a⟩
      · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr
        rcases hr.2 with ⟨a, rfl⟩
        refine ⟨a, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h
          have ha0 : a = 0 := by omega
          rw [ha0, mul_zero] at hr; omega
        · by_contra h
          have hqa : q + 1 ≤ a := by omega
          have h1 : p * (q + 1) ≤ p * a := Nat.mul_le_mul_left p hqa
          have h2 : p * q + s ≤ p * (q + 1) := by nlinarith
          omega
      · intro a ha
        rw [Finset.mem_Icc] at ha
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hp0, ha0]; ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const]
    simp
  -- Factor 2: non-multiples of `p`: each factor is `≡ -1 (mod p^2)`, count has same parity as `q`!
  have hcop_count : ((Finset.Icc 1 (p * q + s - 1)).filter (fun r => ¬ p ∣ r)).card =
      q * (p - 1) + (s - 1) := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (p * q + s - 1)) (p := fun r => p ∣ r)
    have hdiv_card : ((Finset.Icc 1 (p * q + s - 1)).filter (fun r => p ∣ r)).card = q := by
      have hcard_eq : (Finset.Icc 1 q).card = ((Finset.Icc 1 (p * q + s - 1)).filter (fun r => p ∣ r)).card := by
        refine Finset.card_bij (fun a _ => p * a) ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_filter, Finset.mem_Icc]
          have hpa : p * a ≤ p * q := Nat.mul_le_mul_left p ha.2
          exact ⟨⟨by nlinarith, by omega⟩, dvd_mul_right p a⟩
        · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h
        · intro r hr; rw [Finset.mem_filter, Finset.mem_Icc] at hr
          rcases hr.2 with ⟨a, rfl⟩
          refine ⟨a, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · by_contra h
            have ha0 : a = 0 := by omega
            rw [ha0, mul_zero] at hr; omega
          · by_contra h
            have hqa : q + 1 ≤ a := by omega
            have h1 : p * (q + 1) ≤ p * a := Nat.mul_le_mul_left p hqa
            have h2 : p * q + s ≤ p * (q + 1) := by nlinarith
            omega
      rw [← hcard_eq]; simp
    have hIcc_card : (Finset.Icc 1 (p * q + s - 1)).card = p * q + s - 1 := by simp
    have hmul : q * (p - 1) + q = p * q := by zify [show 1 ≤ p by omega]; ring
    omega
  have hcop_part : pValGe p 2
      ((∏ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => ¬ p ∣ r),
        (((p ^ 2 : ℕ) : ℚ) - (r : ℚ)) / (r : ℚ)) - (-1 : ℚ) ^ q) := by
    have hneg_prod : ∏ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => ¬ p ∣ r),
        (((p ^ 2 : ℕ) : ℚ) - (r : ℚ)) / (r : ℚ) =
        (-1 : ℚ) ^ (q * (p - 1) + (s - 1)) *
        ∏ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => ¬ p ∣ r),
          (1 - (p : ℚ) ^ 2 / (r : ℚ)) := by
      have hrewrite : ∀ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => ¬ p ∣ r),
          (((p ^ 2 : ℕ) : ℚ) - (r : ℚ)) / (r : ℚ) = (-1 : ℚ) * (1 - (p : ℚ) ^ 2 / (r : ℚ)) := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr
        have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hr0]; ring
      rw [Finset.prod_congr rfl hrewrite, Finset.prod_mul_distrib, Finset.prod_const, hcop_count]
    have hparity : (-1 : ℚ) ^ (q * (p - 1) + (s - 1)) = (-1 : ℚ) ^ q := by
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have hev1 : Even (q * (p - 1)) := by
        obtain ⟨t, ht⟩ : ∃ t, p - 1 = 2 * t := ⟨(p - 1) / 2, by omega⟩
        exact ⟨q * t, by rw [ht]; ring⟩
      rw [pow_add, hev1.neg_one_pow, one_mul]
      have hs_par : (s - 1) % 2 = q % 2 := by
        have : (p * q + s) % 2 = (q + s) % 2 := by
          obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
          rw [ht]
          have h2 : (2 * t + 1) * q + s = 2 * (t * q) + (q + s) := by ring
          rw [h2]; omega
        omega
      rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hs_ev : Even (s - 1) := Nat.even_iff.mpr (by omega)
        rw [hs_ev.neg_one_pow, (show Even q from ⟨k, hk⟩).neg_one_pow]
      · have hs_od : Odd (s - 1) := Nat.odd_iff.mpr (by omega)
        rw [hs_od.neg_one_pow, (show Odd q from ⟨k, hk⟩).neg_one_pow]
    rw [hneg_prod, hparity]
    have hprod_ge : pValGe p 2
        ((∏ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => ¬ p ∣ r),
          (1 - (p : ℚ) ^ 2 / (r : ℚ))) - 1) := by
      apply prod_sub_one_pValGe _ _ (by omega)
      intro r hr
      rw [Finset.mem_filter] at hr
      have : (1 - (p : ℚ) ^ 2 / (r : ℚ)) - 1 = -((p : ℚ) ^ 2 / (r : ℚ)) := by ring
      rw [this]
      exact pValGe_neg (pValGe_div_coprime hr.2 (pValGe_pow_p 2))
    have hEq : (-1 : ℚ) ^ q * (∏ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => ¬ p ∣ r),
        (1 - (p : ℚ) ^ 2 / (r : ℚ))) - (-1 : ℚ) ^ q =
        (-1 : ℚ) ^ q * ((∏ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => ¬ p ∣ r),
          (1 - (p : ℚ) ^ 2 / (r : ℚ))) - 1) := by ring
    rw [hEq]
    have hsign : pValGe p 0 ((-1 : ℚ) ^ q) := by
      simpa using pValGe_int_nonneg (p := p) ((-1 : ℤ) ^ q)
    simpa using pValGe_mul hsign hprod_ge
  -- Expand `∏_{a=1}^q (1 - p/a) ≡ 1 - p * ∑_{a=1}^q 1/a (mod p^2)`
  have hlin : pValGe p 2
      ((∏ a ∈ Finset.Icc 1 q, (1 - (p : ℚ) / (a : ℚ))) -
        (1 - (p : ℚ) * ∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ))) := by
    have hgen : ∀ S : Finset ℕ, (∀ a ∈ S, 1 ≤ a ∧ a < p) →
        pValGe p 2 ((∏ a ∈ S, (1 - (p : ℚ) / (a : ℚ))) -
          (1 - (p : ℚ) * ∑ a ∈ S, (1 : ℚ) / (a : ℚ))) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp [pValGe_zero]
      | insert a₀ S ha₀ ih =>
        have ha₀_bd := hS a₀ (Finset.mem_insert_self a₀ S)
        have ha₀_ndvd : ¬ p ∣ a₀ := Nat.not_dvd_of_pos_of_lt ha₀_bd.1 ha₀_bd.2
        have hS' : ∀ a ∈ S, 1 ≤ a ∧ a < p := fun a ha => hS a (Finset.mem_insert_of_mem ha)
        have hR := ih hS'
        let E := ∑ a ∈ S, (1 : ℚ) / (a : ℚ)
        let R := (∏ a ∈ S, (1 - (p : ℚ) / (a : ℚ))) - (1 - (p : ℚ) * E)
        have hP : ∏ a ∈ S, (1 - (p : ℚ) / (a : ℚ)) = 1 - (p : ℚ) * E + R := by ring
        have hE0 : pValGe p 0 E := pValGe_sum S _ 0 (fun a ha =>
          pValGe_div_coprime (Nat.not_dvd_of_pos_of_lt (hS' a ha).1 (hS' a ha).2)
            (by simpa using pValGe_nat_nonneg (p := p) 1))
        have h1p0 : pValGe p 0 (1 - (p : ℚ) / (a₀ : ℚ)) := by
          refine pValGe_sub (by simpa using pValGe_nat_nonneg (p := p) 1) ?_
          have h1 : pValGe p 1 ((p : ℚ) / (a₀ : ℚ)) :=
            pValGe_div_coprime ha₀_ndvd (by simpa using pValGe_pow_p (p := p) 1)
          exact pValGe_mono (by omega) h1
        have halg : (∏ a ∈ insert a₀ S, (1 - (p : ℚ) / (a : ℚ))) -
            (1 - (p : ℚ) * ∑ a ∈ insert a₀ S, (1 : ℚ) / (a : ℚ)) =
            (1 - (p : ℚ) / (a₀ : ℚ)) * R + ((p : ℚ) ^ 2 / (a₀ : ℚ)) * E := by
          rw [Finset.prod_insert ha₀, Finset.sum_insert ha₀, hP]
          dsimp only [E]; ring
        rw [halg]
        change pValGe p 2 R at hR
        exact pValGe_add (by simpa using pValGe_mul h1p0 hR)
          (by simpa using pValGe_mul (pValGe_div_coprime ha₀_ndvd (pValGe_pow_p 2)) hE0)
    exact hgen (Finset.Icc 1 q) (fun a ha => by rw [Finset.mem_Icc] at ha; omega)
  -- Combine `hmul_part`, `hcop_part`, `hlin`!
  rw [hmul_part]
  let A := ∏ a ∈ Finset.Icc 1 q, (1 - (p : ℚ) / (a : ℚ))
  let B := ∏ r ∈ (Finset.Icc 1 (p * q + s - 1)).filter (fun r => ¬ p ∣ r),
    (((p ^ 2 : ℕ) : ℚ) - (r : ℚ)) / (r : ℚ)
  have hA0 : pValGe p 0 A := by
    have hA_eq : A = (A - (1 - (p : ℚ) * ∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ))) +
        (1 - (p : ℚ) * ∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ)) := by ring
    rw [hA_eq]
    refine pValGe_add (pValGe_mono (by omega) hlin) (pValGe_sub (by simpa using pValGe_nat_nonneg (p := p) 1) ?_)
    have hH0 : pValGe p 0 (∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ)) :=
      pValGe_sum _ _ 0 (fun a ha => by
        rw [Finset.mem_Icc] at ha
        exact pValGe_div_coprime (Nat.not_dvd_of_pos_of_lt ha.1 (by omega))
          (by simpa using pValGe_nat_nonneg (p := p) 1))
    have h1 : pValGe p 1 ((p : ℚ) * ∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ)) := by
      simpa using pValGe_mul (by simpa using pValGe_pow_p (p := p) 1) hH0
    exact pValGe_mono (by omega) h1
  have hsign0 : pValGe p 0 ((-1 : ℚ) ^ q) := by simpa using pValGe_int_nonneg (p := p) ((-1 : ℤ) ^ q)
  have hsq1 : ((-1 : ℚ) ^ q) * ((-1 : ℚ) ^ q) = 1 := by
    rw [← mul_pow]; norm_num
  have halg : (-1 : ℚ) ^ q * A * B - (1 - (p : ℚ) * ∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ)) =
      ((-1 : ℚ) ^ q * A) * (B - (-1 : ℚ) ^ q) + (A - (1 - (p : ℚ) * ∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ))) := by
    linear_combination A * hsq1
  change (-1 : ℚ) ^ q * A * B - (1 - (p : ℚ) * ∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ)) |> pValGe p 2
  rw [halg]
  change pValGe p 2 (B - (-1 : ℚ) ^ q) at hcop_part
  have hAB : pValGe p 0 ((-1 : ℚ) ^ q * A) := by simpa using pValGe_mul hsign0 hA0
  exact pValGe_add (by simpa using pValGe_mul hAB hcop_part) hlin

private lemma sum_inv_sq_parity_mod_p {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (b : ℕ) :
    pValGe p 1 (∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => s % 2 = b % 2), (1 : ℚ) / (s : ℚ) ^ 2) := by
  have hp : p.Prime := Fact.out
  have h2_ndvd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply pValGe_cancel_coprime h2_ndvd
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let S_same := (Finset.Icc 1 (p - 1)).filter (fun s => s % 2 = b % 2)
  let S_opp := (Finset.Icc 1 (p - 1)).filter (fun s => s % 2 ≠ b % 2)
  have hpart : Finset.Icc 1 (p - 1) = S_same ∪ S_opp := by
    ext s; simp only [S_same, S_opp, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S_same S_opp := by
    rw [Finset.disjoint_filter]; intro s _ h1 h2; exact h2 h1
  have hdiff_opp : pValGe p 1
      ((∑ s ∈ S_same, (1 : ℚ) / (s : ℚ) ^ 2) - (∑ s ∈ S_opp, (1 : ℚ) / (s : ℚ) ^ 2)) := by
    have hopp_eq : ∑ s ∈ S_opp, (1 : ℚ) / (s : ℚ) ^ 2 =
        ∑ s ∈ S_same, (1 : ℚ) / ((p - s : ℕ) : ℚ) ^ 2 := by
      symm
      refine Finset.sum_bij (fun s _ => p - s) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro s hs; rw [Finset.mem_filter, Finset.mem_Icc] at hs ⊢; omega
      · intro a ha b' hb' h; rw [Finset.mem_filter, Finset.mem_Icc] at ha hb'; omega
      · intro t ht; rw [Finset.mem_filter, Finset.mem_Icc] at ht
        exact ⟨p - t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩, by omega⟩
    rw [hopp_eq, ← Finset.sum_sub_distrib]
    apply pValGe_sum
    intro s hs
    rw [Finset.mem_filter, Finset.mem_Icc] at hs
    have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs.1.1 (by omega)
    have hps_ndvd : ¬ p ∣ (p - s) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hden_ndvd : ¬ p ∣ (s ^ 2 * (p - s) ^ 2) := by
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact hs_ndvd (hp.dvd_of_dvd_pow h1)
      · exact hps_ndvd (hp.dvd_of_dvd_pow h2)
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : ((p - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast_sub : ((p - s : ℕ) : ℚ) = (p : ℚ) - (s : ℚ) := by
      have : (p - s) + s = p := by omega
      have hq : ((p - s : ℕ) : ℚ) + (s : ℚ) = (p : ℚ) := by exact_mod_cast this
      linarith
    have hEq : (1 : ℚ) / (s : ℚ) ^ 2 - (1 : ℚ) / ((p - s : ℕ) : ℚ) ^ 2 =
        ((((p : ℤ) * ((p : ℤ) - 2 * (s : ℤ))) : ℤ) : ℚ) / ((s ^ 2 * (p - s) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [hcast_sub] at hps0 ⊢; field_simp [hs0, hps0]; ring
    rw [hEq]
    apply pValGe_div_coprime hden_ndvd
    exact pValGe_int_pow_dvd (k := 1) (by rw [pow_one]; exact dvd_mul_right (p : ℤ) _)
  have hsum_all := sum_inv_sq_mod_p hp5
  rw [hpart, Finset.sum_union hdisj] at hsum_all
  have h2 := pValGe_add hdiff_opp hsum_all
  have halg : (∑ s ∈ S_same, (1 : ℚ) / (s : ℚ) ^ 2) - (∑ s ∈ S_opp, (1 : ℚ) / (s : ℚ) ^ 2) +
      ((∑ s ∈ S_same, (1 : ℚ) / (s : ℚ) ^ 2) + (∑ s ∈ S_opp, (1 : ℚ) / (s : ℚ) ^ 2)) =
      ((2 : ℕ) : ℚ) * ∑ s ∈ S_same, (1 : ℚ) / (s : ℚ) ^ 2 := by push_cast; ring
  rwa [halg] at h2

private lemma scop_i1_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    pValGe p 2
      (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k),
        (Nat.choose (p ^ 2 - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hTodd := sum_inv_sq_p2_odd_mod_p2 hp5
  suffices hdiff : pValGe p 2
      (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k),
        ((Nat.choose (p ^ 2 - 1) (k - 1) : ℚ) - 1) / (k : ℚ) ^ 2) by
    have hadd := pValGe_add hdiff hTodd
    have halg : ∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k),
        (Nat.choose (p ^ 2 - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2 =
        (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k),
          ((Nat.choose (p ^ 2 - 1) (k - 1) : ℚ) - 1) / (k : ℚ) ^ 2) +
        (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k),
          (1 : ℚ) / (k : ℚ) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rwa [halg]
  have hbij : ∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k),
        ((Nat.choose (p ^ 2 - 1) (k - 1) : ℚ) - 1) / (k : ℚ) ^ 2 =
      ∑ q ∈ Finset.range p, ∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
        ((Nat.choose (p ^ 2 - 1) (p * q + s - 1) : ℚ) - 1) / ((p * q + s : ℕ) : ℚ) ^ 2 := by
    have hsig : ∑ q ∈ Finset.range p,
        ∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
          ((Nat.choose (p ^ 2 - 1) (p * q + s - 1) : ℚ) - 1) / ((p * q + s : ℕ) : ℚ) ^ 2 =
        ∑ qs ∈ (Finset.range p).sigma (fun q => (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1)),
          ((Nat.choose (p ^ 2 - 1) (p * qs.1 + qs.2 - 1) : ℚ) - 1) / ((p * qs.1 + qs.2 : ℕ) : ℚ) ^ 2 :=
      Finset.sum_sigma' (Finset.range p)
        (fun q => (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1))
        (fun q s => ((Nat.choose (p ^ 2 - 1) (p * q + s - 1) : ℚ) - 1) / ((p * q + s : ℕ) : ℚ) ^ 2)
    rw [hsig]; symm
    refine Finset.sum_bij (fun qs _ => p * qs.1 + qs.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨q, s⟩ hqs
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hqs
      dsimp only at hqs ⊢
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hle : p * q + s ≤ p ^ 2 - 1 := by
        have h1 : p * q + p ≤ p ^ 2 := by nlinarith
        omega
      refine ⟨⟨by omega, hle⟩, hqs.2.2, ?_⟩
      intro h
      exact Nat.not_dvd_of_pos_of_lt hqs.2.1.1 (by omega) ((Nat.dvd_add_right (dvd_mul_right p q)).mp h)
    · rintro ⟨q₁, s₁⟩ h₁ ⟨q₂, s₂⟩ h₂ hEq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
      dsimp only at h₁ h₂ hEq
      have hq : q₁ = q₂ := by
        have h1 : (p * q₁ + s₁) / p = q₁ := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have h2 : (p * q₂ + s₂) / p = q₂ := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        rw [← h1, ← h2, hEq]
      subst hq
      have hs : s₁ = s₂ := by omega
      subst hs; rfl
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hmod_ne : k % p ≠ 0 := fun h => hk.2.2 (Nat.dvd_of_mod_eq_zero h)
      have hmod_lt : k % p < p := Nat.mod_lt k (by omega)
      have hdiv_lt : k / p < p := by
        have hlt : k < p * p := by rw [← sq]; omega
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      refine ⟨⟨k / p, k % p⟩, ?_, Nat.div_add_mod k p⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      exact ⟨hdiv_lt, ⟨by omega, by omega⟩, by rw [Nat.div_add_mod]; exact hk.2.1⟩
  rw [hbij]
  apply pValGe_sum
  intro q hq
  rw [Finset.mem_range] at hq
  let Hq : ℚ := ∑ a ∈ Finset.Icc 1 q, (1 : ℚ) / (a : ℚ)
  have hHq0 : pValGe p 0 Hq := pValGe_sum _ _ 0 (fun a ha => by
    rw [Finset.mem_Icc] at ha
    exact pValGe_div_coprime (Nat.not_dvd_of_pos_of_lt ha.1 (by omega))
      (by simpa using pValGe_nat_nonneg (p := p) 1))
  have hterm1 : pValGe p 2
      (∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
        ((Nat.choose (p ^ 2 - 1) (p * q + s - 1) : ℚ) - (1 - (p : ℚ) * Hq)) /
          ((p * q + s : ℕ) : ℚ) ^ 2) := by
    apply pValGe_sum
    intro s hs
    rw [Finset.mem_filter, Finset.mem_Icc] at hs
    have hpqs_ndvd : ¬ p ∣ (p * q + s) := by
      intro h
      exact Nat.not_dvd_of_pos_of_lt hs.1.1 (by omega) ((Nat.dvd_add_right (dvd_mul_right p q)).mp h)
    have hden : ¬ p ∣ (p * q + s) ^ 2 := fun h => hpqs_ndvd (hp.dvd_of_dvd_pow h)
    have hEq : ((Nat.choose (p ^ 2 - 1) (p * q + s - 1) : ℚ) - (1 - (p : ℚ) * Hq)) /
        ((p * q + s : ℕ) : ℚ) ^ 2 =
        ((Nat.choose (p ^ 2 - 1) (p * q + s - 1) : ℚ) - (1 - (p : ℚ) * Hq)) /
          (((p * q + s) ^ 2 : ℕ) : ℚ) := by push_cast; rfl
    rw [hEq]
    exact pValGe_div_coprime hden (choose_p2_congr hp5 hq hs.1.1 (by omega) hs.2)
  have hterm2 : pValGe p 2
      (∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
        (-((p : ℚ) * Hq)) / ((p * q + s : ℕ) : ℚ) ^ 2) := by
    have hpull : (∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
        (-((p : ℚ) * Hq)) / ((p * q + s : ℕ) : ℚ) ^ 2) =
        (-((p : ℚ) * Hq)) *
          ∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
            (1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2 := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _; ring
    rw [hpull]
    have hinner : pValGe p 1
        (∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
          (1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2) := by
      have hpar_set : (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1) =
          (Finset.Icc 1 (p - 1)).filter (fun s => s % 2 = (q + 1) % 2) := by
        ext s; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have hpar : (p * q + s) % 2 = (q + s) % 2 := by
          obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
          rw [ht]
          have h2 : (2 * t + 1) * q + s = 2 * (t * q) + (q + s) := by ring
          rw [h2]; omega
        omega
      rw [hpar_set]
      have hdiff : pValGe p 1 (∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => s % 2 = (q + 1) % 2),
          ((1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2 - (1 : ℚ) / (s : ℚ) ^ 2)) := by
        apply pValGe_sum
        intro s hs
        rw [Finset.mem_filter, Finset.mem_Icc] at hs
        have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs.1.1 (by omega)
        have hpqs_ndvd : ¬ p ∣ (p * q + s) := fun h =>
          hs_ndvd ((Nat.dvd_add_right (dvd_mul_right p q)).mp h)
        have hden_ndvd : ¬ p ∣ ((p * q + s) ^ 2 * s ^ 2) := by
          intro h; rcases hp.dvd_mul.mp h with h1 | h2
          · exact hpqs_ndvd (hp.dvd_of_dvd_pow h1)
          · exact hs_ndvd (hp.dvd_of_dvd_pow h2)
        have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpqs0 : ((p * q + s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hEq : (1 : ℚ) / ((p * q + s : ℕ) : ℚ) ^ 2 - (1 : ℚ) / (s : ℚ) ^ 2 =
            (((-((p : ℤ) * (q : ℤ) * ((p : ℤ) * (q : ℤ) + 2 * (s : ℤ)))) : ℤ) : ℚ) /
              (((p * q + s) ^ 2 * s ^ 2 : ℕ) : ℚ) := by
          push_cast; field_simp [hs0, hpqs0]; ring
        rw [hEq]
        apply pValGe_div_coprime hden_ndvd
        exact pValGe_int_pow_dvd (k := 1) (by
          rw [pow_one]
          exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) (q : ℤ)) _))
      have hadd := pValGe_add hdiff (sum_inv_sq_parity_mod_p hp5 (q + 1))
      simpa [Finset.sum_sub_distrib] using hadd
    have hcoeff : pValGe p 1 (-((p : ℚ) * Hq)) :=
      pValGe_neg (by simpa using pValGe_mul (by simpa using pValGe_pow_p (p := p) 1) hHq0)
    simpa using pValGe_mul hcoeff hinner
  have hadd := pValGe_add hterm1 hterm2
  have halg : ∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
      ((Nat.choose (p ^ 2 - 1) (p * q + s - 1) : ℚ) - 1) / ((p * q + s : ℕ) : ℚ) ^ 2 =
      (∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
        ((Nat.choose (p ^ 2 - 1) (p * q + s - 1) : ℚ) - (1 - (p : ℚ) * Hq)) /
          ((p * q + s : ℕ) : ℚ) ^ 2) +
      (∑ s ∈ (Finset.Icc 1 (p - 1)).filter (fun s => (p * q + s) % 2 = 1),
        (-((p : ℚ) * Hq)) / ((p * q + s : ℕ) : ℚ) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; ring
  rwa [halg]

/-! ### Section 7: Final theorem -/

theorem OMA.solution : OMA.R_oeis_a332786_R1_H1_R2.H1 := by
  intro p i hp hp5 hi
  have : Fact p.Prime := ⟨hp⟩
  change pValGe p 6
    (((p ^ (i + 1) : ℕ) : ℚ) *
      ((-1 / ((p ^ (i + 1) : ℕ) : ℚ)) + ∑ j ∈ Finset.Icc 1 (p ^ (i + 1)), (2 : ℚ) ^ (j - 1) / (j : ℚ)) -
     ((p ^ i : ℕ) : ℚ) *
      ((-1 / ((p ^ i : ℕ) : ℚ)) + ∑ j ∈ Finset.Icc 1 (p ^ i), (2 : ℚ) ^ (j - 1) / (j : ℚ)))
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hodd_pow : ∀ e : ℕ, (p ^ e) % 2 = 1 := fun e => by
    exact Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
  have hpow_pos : ∀ e : ℕ, 1 ≤ p ^ e := fun e => Nat.one_le_pow e p (by omega)
  rw [f_odd_eq (p ^ (i + 1)) (hpow_pos _) (hodd_pow _),
      f_odd_eq (p ^ i) (hpow_pos _) (hodd_pow _)]
  -- Split the `p^(i+1)` sum into `p ∣ k` (`k = p * m`) and `¬ p ∣ k`
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 (p ^ (i + 1) - 1)).filter (fun k => k % 2 = 1)) (fun k => p ∣ k)]
  have hdiv_reindex :
      ∑ k ∈ ((Finset.Icc 1 (p ^ (i + 1) - 1)).filter (fun k => k % 2 = 1)).filter (fun k => p ∣ k),
        ((p ^ (i + 1) : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ (i + 1) - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2 =
      ∑ m ∈ (Finset.Icc 1 (p ^ i - 1)).filter (fun m => m % 2 = 1),
        ((p ^ i : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ (i + 1) - 1) (p * m - 1) : ℚ) / (m : ℚ) ^ 2 := by
    symm
    refine Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by nlinarith, ?_⟩, ?_⟩, dvd_mul_right p m⟩
      · have hle : p * m + p ≤ p ^ (i + 1) := by
          have hm1 : m + 1 ≤ p ^ i := by omega
          rw [pow_succ']
          calc p * m + p = p * (m + 1) := by ring
            _ ≤ p * p ^ i := Nat.mul_le_mul_left p hm1
        omega
      · rw [Nat.mul_mod, hp_odd, hm.2]
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨m, rfl⟩
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
      · by_contra h
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hk; omega
      · by_contra h
        have hge : p ^ i ≤ m := by omega
        have : p ^ (i + 1) ≤ p * m := by rw [pow_succ']; exact Nat.mul_le_mul_left p hge
        omega
      · have := hk.1.2
        rw [Nat.mul_mod, hp_odd] at this
        omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast [pow_succ']
      field_simp [hp0, hm0]
  rw [hdiv_reindex]
  have hgroup :
      (∑ m ∈ (Finset.Icc 1 (p ^ i - 1)).filter (fun m => m % 2 = 1),
        ((p ^ i : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ (i + 1) - 1) (p * m - 1) : ℚ) / (m : ℚ) ^ 2) +
      (∑ k ∈ ((Finset.Icc 1 (p ^ (i + 1) - 1)).filter (fun k => k % 2 = 1)).filter (fun k => ¬ p ∣ k),
        ((p ^ (i + 1) : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ (i + 1) - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2) -
      (∑ m ∈ (Finset.Icc 1 (p ^ i - 1)).filter (fun m => m % 2 = 1),
        ((p ^ i : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ i - 1) (m - 1) : ℚ) / (m : ℚ) ^ 2) =
      (∑ m ∈ (Finset.Icc 1 (p ^ i - 1)).filter (fun m => m % 2 = 1),
        ((p ^ i : ℕ) : ℚ) ^ 2 / (m : ℚ) ^ 2 *
          ((Nat.choose (p ^ (i + 1) - 1) (p * m - 1) : ℚ) - (Nat.choose (p ^ i - 1) (m - 1) : ℚ))) +
      (∑ k ∈ ((Finset.Icc 1 (p ^ (i + 1) - 1)).filter (fun k => k % 2 = 1)).filter (fun k => ¬ p ∣ k),
        ((p ^ (i + 1) : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ (i + 1) - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2) := by
    have hsub : (∑ m ∈ (Finset.Icc 1 (p ^ i - 1)).filter (fun m => m % 2 = 1),
          ((p ^ i : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ (i + 1) - 1) (p * m - 1) : ℚ) / (m : ℚ) ^ 2) -
        (∑ m ∈ (Finset.Icc 1 (p ^ i - 1)).filter (fun m => m % 2 = 1),
          ((p ^ i : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ i - 1) (m - 1) : ℚ) / (m : ℚ) ^ 2) =
        ∑ m ∈ (Finset.Icc 1 (p ^ i - 1)).filter (fun m => m % 2 = 1),
          ((p ^ i : ℕ) : ℚ) ^ 2 / (m : ℚ) ^ 2 *
            ((Nat.choose (p ^ (i + 1) - 1) (p * m - 1) : ℚ) - (Nat.choose (p ^ i - 1) (m - 1) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    linarith
  rw [hgroup]
  apply pValGe_add
  · -- Piece 1 (`S_div`): each term has `p`-adic valuation ≥ `2 + (i + 3) ≥ 6`!
    apply pValGe_sum
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hmp : m < p ^ i := by omega
    rw [choose_mul_p_ratio hp hp5 hm.1.1 (Nat.le_of_lt hmp)]
    have hfactor : (Nat.choose (p ^ i - 1) (m - 1) : ℚ) *
        (∏ q ∈ Finset.range m, ∏ s ∈ Finset.Icc 1 (p - 1),
          (1 - (p : ℚ) ^ (i + 1) / ((p * q + s : ℕ) : ℚ))) -
        (Nat.choose (p ^ i - 1) (m - 1) : ℚ) =
        (Nat.choose (p ^ i - 1) (m - 1) : ℚ) *
          ((∏ q ∈ Finset.range m, ∏ s ∈ Finset.Icc 1 (p - 1),
            (1 - (p : ℚ) ^ (i + 1) / ((p * q + s : ℕ) : ℚ))) - 1) := by ring
    rw [hfactor]
    -- `p^(2*i) / m^2` has valuation ≥ 2 since `m < p^i` ⇒ `padicValNat p m ≤ i - 1`
    have hpm_val : pValGe p 2 (((p ^ i : ℕ) : ℚ) ^ 2 / (m : ℚ) ^ 2) := by
      let v := padicValNat p m
      have hm0 : m ≠ 0 := by omega
      have hvdvd : p ^ v ∣ m := pow_padicValNat_dvd
      have hv_lt : v < i := by
        by_contra hge
        have hle : p ^ i ≤ p ^ v := Nat.pow_le_pow_right (by omega) (by omega)
        have hle2 : p ^ v ≤ m := Nat.le_of_dvd (by omega) hvdvd
        omega
      rcases hvdvd with ⟨u, hu⟩
      have hu_ndvd : ¬ p ∣ u := by
        intro h
        have h1 : p ^ (v + 1) ∣ m := by
          rw [hu, pow_succ]; exact mul_dvd_mul_left (p ^ v) h
        have h2 : v + 1 ≤ padicValNat p m := (padicValNat_dvd_iff_le hm0).mp h1
        omega
      have hu2_ndvd : ¬ p ∣ u ^ 2 := fun h => hu_ndvd (hp.dvd_of_dvd_pow h)
      have hEq : ((p ^ i : ℕ) : ℚ) ^ 2 / (m : ℚ) ^ 2 =
          ((p : ℚ) ^ (2 * (i - v))) / ((u ^ 2 : ℕ) : ℚ) := by
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hu_ndvd (dvd_zero p))
        rw [hu]
        have hpow_eq : (p : ℚ) ^ (2 * (i - v)) * (p : ℚ) ^ (2 * v) = (p : ℚ) ^ (2 * i) := by
          rw [← pow_add]; congr 1; omega
        push_cast
        rw [← pow_mul, mul_pow, ← pow_mul]
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc (p : ℚ) ^ (i * 2) * (u : ℚ) ^ 2
            = (p : ℚ) ^ (2 * i) * (u : ℚ) ^ 2 := by rw [mul_comm i 2]
          _ = (p : ℚ) ^ (2 * (i - v)) * (p : ℚ) ^ (2 * v) * (u : ℚ) ^ 2 := by rw [hpow_eq]
          _ = (p : ℚ) ^ (2 * (i - v)) * ((p : ℚ) ^ (v * 2) * (u : ℚ) ^ 2) := by rw [mul_comm v 2]; ring
      rw [hEq]
      exact pValGe_mono (by omega) (pValGe_div_coprime hu2_ndvd (pValGe_pow_p (2 * (i - v))))
    have hprod_val : pValGe p ((i : ℤ) + 3)
        ((∏ q ∈ Finset.range m, ∏ s ∈ Finset.Icc 1 (p - 1),
          (1 - (p : ℚ) ^ (i + 1) / ((p * q + s : ℕ) : ℚ))) - 1) :=
      prod_sub_one_pValGe (Finset.range m) _ (by omega) (fun q _ => prod_block_congr hp5 i q hi)
    have hch0 : pValGe p 0 (Nat.choose (p ^ i - 1) (m - 1) : ℚ) := pValGe_nat_nonneg _
    have hprod2 : pValGe p ((i : ℤ) + 3)
        ((Nat.choose (p ^ i - 1) (m - 1) : ℚ) *
          ((∏ q ∈ Finset.range m, ∏ s ∈ Finset.Icc 1 (p - 1),
            (1 - (p : ℚ) ^ (i + 1) / ((p * q + s : ℕ) : ℚ))) - 1)) := by
      simpa using pValGe_mul hch0 hprod_val
    exact pValGe_mono (by omega) (pValGe_mul hpm_val hprod2)
  · -- Piece 2 (`S_cop`): trivial for `i ≥ 2`, and `p^4 * O(p^2)` for `i = 1`!
    by_cases hi2 : 2 ≤ i
    · apply pValGe_sum
      intro k hk
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk2_ndvd : ¬ p ∣ k ^ 2 := fun h => hk.2 (hp.dvd_of_dvd_pow h)
      have hEq : ((p ^ (i + 1) : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ (i + 1) - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2 =
          ((p : ℚ) ^ (2 * (i + 1)) * (Nat.choose (p ^ (i + 1) - 1) (k - 1) : ℚ)) / ((k ^ 2 : ℕ) : ℚ) := by
        push_cast; rw [← pow_mul, mul_comm (i + 1) 2]
      rw [hEq]
      have hnum : pValGe p ((2 * (i + 1) : ℕ) : ℤ)
          ((p : ℚ) ^ (2 * (i + 1)) * (Nat.choose (p ^ (i + 1) - 1) (k - 1) : ℚ)) := by
        simpa using pValGe_mul (pValGe_pow_p (2 * (i + 1))) (pValGe_nat_nonneg _)
      exact pValGe_mono (by omega) (pValGe_div_coprime hk2_ndvd hnum)
    · have hi1 : i = 1 := by omega
      subst hi1
      have hfactor :
          ∑ k ∈ ((Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1)).filter (fun k => ¬ p ∣ k),
            ((p ^ 2 : ℕ) : ℚ) ^ 2 * (Nat.choose (p ^ 2 - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2 =
          (p : ℚ) ^ 4 * ∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k),
            (Nat.choose (p ^ 2 - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2 := by
        rw [Finset.mul_sum]
        have hset : ((Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1)).filter (fun k => ¬ p ∣ k) =
            (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k) := by
          ext k; simp only [Finset.mem_filter]; tauto
        rw [hset]
        apply Finset.sum_congr rfl; intro k _; push_cast; ring
      rw [hfactor]
      have hsum2 : pValGe p 2
          (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => k % 2 = 1 ∧ ¬ p ∣ k),
            (Nat.choose (p ^ 2 - 1) (k - 1) : ℚ) / (k : ℚ) ^ 2) :=
        scop_i1_bound hp5
      simpa using pValGe_mul (pValGe_pow_p (p := p) 4) hsum2
