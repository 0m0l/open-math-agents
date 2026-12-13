import OMAStatements.S_mo_300569
import Mathlib

open Filter
open scoped Topology

namespace P300569

open Real

lemma icc_succ (M : ℕ) : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
    insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega

/-- Dirichlet kernel, multiplied out. -/
lemma dir (M : ℕ) (θ : ℝ) :
    2 * sin (θ / 2) * ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cos ((j : ℝ) * θ) =
      2 * sin (((M : ℝ) + 1 / 2) * θ) := by
  induction M with
  | zero => simp; ring_nf
  | succ M ih =>
    rw [icc_succ, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega)]
    have e1 : 2 * sin (θ / 2) * (cos ((((-((M + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * θ) +
        (cos ((((M + 1 : ℕ) : ℤ) : ℝ) * θ) +
          ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cos ((j : ℝ) * θ))) =
        4 * sin (θ / 2) * cos (((M : ℝ) + 1) * θ) +
          2 * sin (θ / 2) * ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cos ((j : ℝ) * θ) := by
      push_cast
      rw [show (-((M : ℝ) + 1)) * θ = -(((M : ℝ) + 1) * θ) by ring, cos_neg]; ring
    rw [e1, ih]
    have : ((M + 1 : ℕ) : ℝ) + 1 / 2 = ((M : ℝ) + 1 / 2) + 1 := by push_cast; ring
    rw [this]
    have h1 : sin ((((M : ℝ) + 1 / 2) + 1) * θ) = sin (((M : ℝ) + 1) * θ + θ / 2) := by ring_nf
    have h2 : sin (((M : ℝ) + 1 / 2) * θ) = sin (((M : ℝ) + 1) * θ - θ / 2) := by ring_nf
    rw [h1, h2, sin_add, sin_sub]; ring

lemma cos_sum (N : ℕ) (t : ℝ) :
    2 * sin (t / 2) * ∑ m ∈ Finset.range (N + 1), cos ((m : ℝ) * t) =
      sin (((N : ℝ) + 1 / 2) * t) + sin (t / 2) := by
  induction N with
  | zero => simp; ring_nf
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have h1 : sin (((N : ℝ) + 1 + 1 / 2) * t) = sin (((N : ℝ) + 1) * t + t / 2) := by ring_nf
    have h2 : sin (((N : ℝ) + 1 / 2) * t) = sin (((N : ℝ) + 1) * t - t / 2) := by ring_nf
    rw [h1, h2, sin_add, sin_sub]; ring

lemma sin_sum (N : ℕ) (t : ℝ) :
    2 * sin (t / 2) * ∑ m ∈ Finset.range (N + 1), sin ((m : ℝ) * t) =
      cos (t / 2) - cos (((N : ℝ) + 1 / 2) * t) := by
  induction N with
  | zero => simp; ring_nf
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have h1 : cos (((N : ℝ) + 1 + 1 / 2) * t) = cos (((N : ℝ) + 1) * t + t / 2) := by ring_nf
    have h2 : cos (((N : ℝ) + 1 / 2) * t) = cos (((N : ℝ) + 1) * t - t / 2) := by ring_nf
    rw [h1, h2, cos_add, cos_sub]; ring

lemma double_sum (N : ℕ) (t : ℝ) :
    ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1), cos (((m : ℝ) - m') * t) =
      (∑ m ∈ Finset.range (N + 1), cos ((m : ℝ) * t)) ^ 2 +
        (∑ m ∈ Finset.range (N + 1), sin ((m : ℝ) * t)) ^ 2 := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [sub_mul, cos_sub]

lemma fejer_eq (N : ℕ) (t : ℝ) (ht : sin (t / 2) ≠ 0) :
    sin (((N : ℝ) + 1) * t / 2) ^ 2 / (((N : ℝ) + 1) * sin (t / 2) ^ 2) =
      (∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1), cos (((m : ℝ) - m') * t)) /
        ((N : ℝ) + 1) := by
  rw [double_sum]
  have hc := cos_sum N t
  have hs := sin_sum N t
  set C := ∑ m ∈ Finset.range (N + 1), cos ((m : ℝ) * t)
  set S := ∑ m ∈ Finset.range (N + 1), sin ((m : ℝ) * t)
  have key : (2 * sin (t / 2)) ^ 2 * (C ^ 2 + S ^ 2) = 4 * sin (((N : ℝ) + 1) * t / 2) ^ 2 := by
    have : (2 * sin (t / 2)) ^ 2 * (C ^ 2 + S ^ 2) = (2 * sin (t / 2) * C) ^ 2 +
        (2 * sin (t / 2) * S) ^ 2 := by ring
    rw [this, hc, hs]
    set a := ((N : ℝ) + 1 / 2) * t
    set b := t / 2
    set x := ((N : ℝ) + 1) * t / 2
    have e : a + b = 2 * x := by simp only [a, b, x]; ring
    have hcos : cos (a + b) = 1 - 2 * sin x ^ 2 := by
      rw [e, cos_two_mul]; linear_combination 2 * sin_sq_add_cos_sq x
    rw [cos_add] at hcos
    linear_combination sin_sq_add_cos_sq a + sin_sq_add_cos_sq b - 2 * hcos
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs2 : 0 < sin (t / 2) ^ 2 := by positivity
  field_simp
  nlinarith [key]

lemma sin_close (y : ℝ) (hy : |y| ≤ 1) : |sin y - y| ≤ |y| ^ 3 / 4 := by
  have h := Real.sin_bound hy
  have h3 : |y ^ 3 / 6| = |y| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
  have h5 : |y| ^ 5 ≤ |y| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hy (by norm_num)
  have e : sin y - y = (sin y - (y - y ^ 3 / 6)) - y ^ 3 / 6 := by ring
  rw [e]
  calc _ ≤ |sin y - (y - y ^ 3 / 6)| + |y ^ 3 / 6| := abs_sub _ _
    _ ≤ |y| ^ 5 / 100 + |y| ^ 3 / 6 := by rw [h3]; linarith
    _ ≤ |y| ^ 3 / 4 := by nlinarith [pow_nonneg (abs_nonneg y) 3]

lemma sin_lower (u : ℝ) (hu : |u| ≤ 1 / 2) : |u| / 2 ≤ |sin u| := by
  have e2 := sin_close u (by linarith)
  have hu2 : |u| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg u]
  have : |u| ^ 3 ≤ |u| / 4 := by
    have : |u| ^ 3 = |u| * |u| ^ 2 := by ring
    rw [this]; nlinarith [abs_nonneg u]
  have h := abs_sub_abs_le_abs_sub u (sin u)
  rw [abs_sub_comm] at h
  linarith [abs_nonneg u]

lemma ratio_close (u δ : ℝ) (hu0 : u ≠ 0) (hu : |u| ≤ 1 / 2) (hδ : |δ| ≤ 1 / 2) :
    |sin (2 * δ * u) / sin u - 2 * δ| ≤ u ^ 2 := by
  have hau : 0 < |u| := abs_pos.mpr hu0
  have h2 : |2 * δ * u| ≤ |u| := by
    rw [abs_mul, abs_mul, abs_two]; nlinarith [abs_nonneg u]
  have e1 := sin_close (2 * δ * u) (by linarith)
  have e2 := sin_close u (by linarith)
  have hsu : |u| / 2 ≤ |sin u| := by
    have := abs_sub_abs_le_abs_sub (sin u) u
    have hu2 : |u| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg u]
    have : |u| ^ 3 ≤ |u| / 4 := by
      have : |u| ^ 3 = |u| * |u| ^ 2 := by ring
      rw [this]; nlinarith [abs_nonneg u]
    have := abs_sub_comm (sin u) u
    nlinarith [abs_sub_abs_le_abs_sub u (sin u)]
  have hs0 : sin u ≠ 0 := fun h => by rw [h, abs_zero] at hsu; linarith
  have hnum : |sin (2 * δ * u) - 2 * δ * sin u| ≤ |u| ^ 3 / 2 := by
    have e : sin (2 * δ * u) - 2 * δ * sin u = (sin (2 * δ * u) - 2 * δ * u) - 2 * δ * (sin u - u) := by
      ring
    rw [e]
    have hc : |2 * δ * u| ^ 3 ≤ |u| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h2 3
    calc _ ≤ |sin (2 * δ * u) - 2 * δ * u| + |2 * δ * (sin u - u)| := abs_sub _ _
      _ ≤ |u| ^ 3 / 4 + 1 * (|u| ^ 3 / 4) := by
          rw [abs_mul (2 * δ)]
          have : |2 * δ| ≤ 1 := by rw [abs_mul, abs_two]; linarith
          gcongr
          · linarith
      _ = |u| ^ 3 / 2 := by ring
  have e : sin (2 * δ * u) / sin u - 2 * δ = (sin (2 * δ * u) - 2 * δ * sin u) / sin u := by
    field_simp
  rw [e, abs_div, div_le_iff₀ (abs_pos.mpr hs0)]
  calc _ ≤ |u| ^ 3 / 2 := hnum
    _ = u ^ 2 * (|u| / 2) := by rw [← sq_abs u]; ring
    _ ≤ u ^ 2 * |sin u| := by gcongr

lemma neg_one_zpow (m m' : ℕ) : (-1 : ℝ) ^ (((m : ℤ) - (m' : ℤ)) : ℤ) = (-1) ^ (m + m') := by
  rw [show ((m : ℤ) - (m' : ℤ)) = ((m + m' : ℕ) : ℤ) - ((2 * m' : ℕ) : ℤ) by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have h2 : (-1 : ℝ) ^ (2 * m') = 1 := Even.neg_one_pow ⟨m', by ring⟩
  rw [h2, div_one]

lemma D_eq (M n N : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : (M : ℝ) + 1 / 2 = π * n + δ)
    (hδ1 : |δ| ≤ 1 / 2) (hNn : N ≤ n) (m m' : ℕ) (hm : m ≤ N) (hm' : m' ≤ N) :
    |∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cos ((j : ℝ) * (((m : ℝ) - m') / n)) -
      (if m = m' then 2 * π * n else 0) - (-1) ^ (m + m') * (2 * δ)| ≤ ((N : ℝ) / n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hmm : m = m'
  · subst hmm
    simp only [sub_self, zero_div, mul_zero, cos_zero, Finset.sum_const, Int.card_Icc,
      nsmul_eq_mul, mul_one, if_true]
    have h1 : ((-1 : ℝ)) ^ (m + m) = 1 := Even.neg_one_pow ⟨m, rfl⟩
    have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [h1, this]; push_cast
    rw [show (2 * (M : ℝ) + 1) - 2 * π * n - 1 * (2 * δ) = 0 by linarith, abs_zero]
    positivity
  · have hmm' : ((m : ℝ) - m') ≠ 0 := by
      intro h; apply hmm; exact_mod_cast (sub_eq_zero.mp h)
    rw [if_neg hmm, sub_zero]
    set θ := ((m : ℝ) - m') / n with hθ
    set u := θ / 2 with hu
    have hu0 : u ≠ 0 := by
      rw [hu, hθ]; exact div_ne_zero (div_ne_zero hmm' hn'.ne') two_ne_zero
    have hmN : |(m : ℝ) - m'| ≤ N := by
      rw [abs_le]; constructor
      · have : (m' : ℝ) ≤ N := by exact_mod_cast hm'
        have : (0 : ℝ) ≤ m := by positivity
        linarith
      · have : (m : ℝ) ≤ N := by exact_mod_cast hm
        have : (0 : ℝ) ≤ m' := by positivity
        linarith
    have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
    have hub : |u| ≤ (N : ℝ) / (2 * n) := by
      rw [hu, hθ, abs_div, abs_div, abs_of_pos hn', abs_two, div_div, mul_comm (n : ℝ) 2]
      exact div_le_div_of_nonneg_right hmN (by positivity)
    have hu1 : |u| ≤ 1 / 2 := by
      refine le_trans hub ?_
      rw [div_le_iff₀ (by positivity)]; linarith
    have hsl := sin_lower u hu1
    have hs0 : sin u ≠ 0 := by
      intro h; rw [h, abs_zero] at hsl; have := abs_pos.mpr hu0; linarith
    have hD := dir M θ
    have harg : ((M : ℝ) + 1 / 2) * θ = 2 * δ * u + ((((m : ℤ) - (m' : ℤ)) : ℤ) : ℝ) * π := by
      rw [hδ, hu, hθ]; push_cast; field_simp; ring
    rw [harg, sin_add_int_mul_pi, neg_one_zpow] at hD
    have hsum : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cos ((j : ℝ) * θ) =
        (-1) ^ (m + m') * (sin (2 * δ * u) / sin u) := by
      rw [← hu] at hD
      field_simp
      linarith
    rw [hsum]
    have e : (-1 : ℝ) ^ (m + m') * (sin (2 * δ * u) / sin u) - (-1) ^ (m + m') * (2 * δ) =
        (-1) ^ (m + m') * (sin (2 * δ * u) / sin u - 2 * δ) := by ring
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine le_trans (ratio_close u δ hu0 hu1 hδ1) ?_
    rw [← sq_abs u]
    have h0 : 0 ≤ |u| := abs_nonneg u
    have : |u| ≤ (N : ℝ) / n := le_trans hub (by
      rw [div_le_div_iff₀ (by positivity) hn']; nlinarith [Nat.cast_nonneg (α := ℝ) N])
    exact pow_le_pow_left₀ h0 this 2

lemma idx (n : ℕ) (hn : 0 < n) :
    (Finset.Icc (-⌈π * (n : ℝ)⌉) ⌈π * (n : ℝ)⌉).filter
      (fun j : ℤ => -(π * (n : ℝ)) < (j : ℝ) ∧ (j : ℝ) < π * (n : ℝ)) =
      Finset.Icc (-((⌊π * (n : ℝ)⌋₊ : ℕ) : ℤ)) ((⌊π * (n : ℝ)⌋₊ : ℕ) : ℤ) := by
  have hb0 : 0 ≤ π * (n : ℝ) := by positivity
  set M := ⌊π * (n : ℝ)⌋₊ with hM
  have h1 : (M : ℝ) ≤ π * n := Nat.floor_le hb0
  have h2 : π * n < M + 1 := Nat.lt_floor_add_one _
  have hirr : Irrational (π * n) := irrational_pi.mul_natCast hn.ne'
  have key : ∀ j : ℤ, (j : ℝ) < π * n ↔ j ≤ M := by
    intro j
    constructor
    · intro h
      have : (j : ℝ) < ((M : ℤ) : ℝ) + 1 := by push_cast; linarith
      have : j < (M : ℤ) + 1 := by exact_mod_cast this
      omega
    · intro h
      have : (j : ℝ) ≤ ((M : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this
      have hne : (j : ℝ) ≠ π * n := fun e => hirr ⟨j, by rw [← e]; simp⟩
      exact lt_of_le_of_ne (by linarith) hne
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have k1 := key j
  have k2 := key (-j)
  push_cast at k2
  have hc : (M : ℤ) ≤ ⌈π * (n : ℝ)⌉ := by
    have : ((M : ℤ) : ℝ) ≤ ⌈π * (n : ℝ)⌉ := by push_cast; exact le_trans h1 (Int.le_ceil _)
    exact_mod_cast this
  constructor
  · rintro ⟨_, hl, hr⟩
    have := k1.mp hr
    have := k2.mp (by linarith)
    omega
  · rintro ⟨hl, hr⟩
    have a1 := k1.mpr hr
    have a2 := k2.mpr (by omega)
    exact ⟨⟨by omega, by omega⟩, by linarith, a1⟩

lemma fejer_double (N n : ℕ) (hn : 0 < n) (j : ℤ) (hj : |(j : ℝ)| ≤ π * n) :
    (if (j : ℝ) / n = 0 then (N : ℝ) + 1 else
      sin (((N : ℝ) + 1) * ((j : ℝ) / n) / 2) ^ 2 / (((N : ℝ) + 1) * sin ((j : ℝ) / n / 2) ^ 2)) =
      (∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
        cos ((j : ℝ) * (((m : ℝ) - m') / n))) / ((N : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  split_ifs with h0
  · have hj0 : (j : ℝ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h hn'.ne'
    simp only [hj0, zero_mul, cos_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    push_cast; field_simp
  · rw [fejer_eq N _ ?_]
    · congr 1
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
      congr 1; ring
    · intro hs
      have hlt1 : -π < (j : ℝ) / n / 2 := by
        rw [abs_le] at hj
        rw [div_div, lt_div_iff₀ (by positivity)]; nlinarith [pi_pos]
      have hlt2 : (j : ℝ) / n / 2 < π := by
        rw [abs_le] at hj
        rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
      have := (sin_eq_zero_iff_of_lt_of_lt hlt1 hlt2).mp hs
      apply h0; linarith

lemma alt_sum (N : ℕ) : ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m = if Even N then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd N with h | h
    · have h1 : ¬ Even (N + 1) := Nat.not_even_iff_odd.mpr (Even.add_one h)
      rw [if_pos h, if_neg h1, Odd.neg_one_pow (Even.add_one h)]; ring
    · have h1 : Even (N + 1) := Odd.add_one h
      rw [if_neg (Nat.not_even_iff_odd.mpr h), if_pos h1, Even.neg_one_pow h1]; ring

lemma fejer_double' (N n : ℕ) (hn : 0 < n) (j : ℤ) (hj : |(j : ℝ)| ≤ π * n) :
    OMA.S_mo_300569.fejer N ((j : ℝ) / n) =
      (∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
        cos ((j : ℝ) * (((m : ℝ) - m') / n))) / ((N : ℝ) + 1) := by
  rw [← fejer_double N n hn j hj]
  unfold OMA.S_mo_300569.fejer
  congr 1

lemma rem_bound (N n : ℕ) (hn : 0 < n) (hNn : N ≤ n) :
    |OMA.S_mo_300569.remainder N n| ≤
      (1 + ((N : ℝ) + 1) ^ 2 * ((N : ℝ) / n) ^ 2) / (n * ((N : ℝ) + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  unfold OMA.S_mo_300569.remainder
  simp only []
  rw [idx n hn]
  set M := ⌊π * (n : ℝ)⌋₊ with hM
  have hb0 : 0 ≤ π * (n : ℝ) := by positivity
  have h1 : (M : ℝ) ≤ π * n := Nat.floor_le hb0
  have h2 : π * n < M + 1 := Nat.lt_floor_add_one _
  set δ := (M : ℝ) + 1 / 2 - π * n with hδdef
  have hδ : (M : ℝ) + 1 / 2 = π * n + δ := by rw [hδdef]; ring
  have hδ1 : |δ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hfe : ∀ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), OMA.S_mo_300569.fejer N ((j : ℝ) / n) =
      (∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
        cos ((j : ℝ) * (((m : ℝ) - m') / n))) / ((N : ℝ) + 1) := by
    intro j hj
    apply fejer_double' N n hn j
    rw [Finset.mem_Icc] at hj
    have a : ((-(M : ℤ) : ℤ) : ℝ) ≤ j := by exact_mod_cast hj.1
    have b : (j : ℝ) ≤ ((M : ℤ) : ℝ) := by exact_mod_cast hj.2
    push_cast at a b
    rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_congr rfl hfe, ← Finset.sum_div, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.Icc (-(M : ℤ)) (M : ℤ))]
  set A : ℕ → ℕ → ℝ := fun m m' => ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    cos ((j : ℝ) * (((m : ℝ) - m') / n)) with hA
  have hAb : ∀ m ∈ Finset.range (N + 1), ∀ m' ∈ Finset.range (N + 1),
      |A m m' - (if m = m' then 2 * π * n else 0) - (-1) ^ (m + m') * (2 * δ)| ≤
        ((N : ℝ) / n) ^ 2 := by
    intro m hm m' hm'
    exact D_eq M n N hn δ hδ hδ1 hNn m m' (by simp at hm; omega) (by simp at hm'; omega)
  set E := ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
    (A m m' - (if m = m' then 2 * π * n else 0) - (-1) ^ (m + m') * (2 * δ)) with hE
  have hEb : |E| ≤ ((N : ℝ) + 1) ^ 2 * ((N : ℝ) / n) ^ 2 := by
    calc |E| ≤ ∑ m ∈ Finset.range (N + 1), |∑ m' ∈ Finset.range (N + 1),
          (A m m' - (if m = m' then 2 * π * n else 0) - (-1) ^ (m + m') * (2 * δ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1), ((N : ℝ) / n) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          exact Finset.sum_le_sum fun m' hm' => hAb m hm m' hm'
      _ = ((N : ℝ) + 1) ^ 2 * ((N : ℝ) / n) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hsplit : ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1), A m m' =
      ((N : ℝ) + 1) * (2 * π * n) + 2 * δ * (if Even N then 1 else 0) ^ 2 + E := by
    have e1 : ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
        (if m = m' then 2 * π * (n : ℝ) else 0) = ((N : ℝ) + 1) * (2 * π * n) := by
      simp only [Finset.sum_ite_eq, Finset.mem_range]
      rw [Finset.sum_congr rfl (fun m hm => if_pos (Finset.mem_range.mp hm))]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have e2 : ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1),
        ((-1 : ℝ) ^ (m + m') * (2 * δ)) = 2 * δ * (if Even N then 1 else 0) ^ 2 := by
      rw [← alt_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [pow_add]; ring
    rw [hE, ← e1, ← e2]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    ring
  rw [hsplit]
  have hs : (0 : ℝ) ≤ (if Even N then 1 else 0) ^ 2 ∧ (if Even N then (1 : ℝ) else 0) ^ 2 ≤ 1 := by
    split_ifs <;> norm_num
  have e : 2 * π - (((N : ℝ) + 1) * (2 * π * n) + 2 * δ * (if Even N then 1 else 0) ^ 2 + E) /
      ((N : ℝ) + 1) / n = -(2 * δ * (if Even N then 1 else 0) ^ 2 + E) / (n * ((N : ℝ) + 1)) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < n * ((N : ℝ) + 1) by positivity), abs_neg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc |2 * δ * (if Even N then 1 else 0) ^ 2 + E| ≤ |2 * δ * (if Even N then (1 : ℝ) else 0) ^ 2| + |E| :=
        abs_add_le _ _
    _ ≤ 1 + ((N : ℝ) + 1) ^ 2 * ((N : ℝ) / n) ^ 2 := by
        gcongr
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hs.1]
        nlinarith [hs.1, hs.2, abs_nonneg δ]

end P300569

open P300569 in
theorem OMA.solution : type_of% @OMA.S_mo_300569.main := by
  intro K hK
  refine ⟨0, fun n hn => ?_⟩
  have hev : ∀ᶠ N : ℕ in atTop, K / 2 * (N : ℝ) ^ 2 ≤ n N := by
    have := hn.eventually (lt_mem_nhds (show K / 2 < K by linarith))
    filter_upwards [this, eventually_gt_atTop 0] with N h hN
    have hN' : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [lt_div_iff₀ hN'] at h; linarith
  set C : ℝ := (1 + 16 / K ^ 2) * (2 / K) with hC
  have hlim : Tendsto (fun N : ℕ => C * (1 / (N : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hlim
  filter_upwards [hev, eventually_ge_atTop (⌈2 / K⌉₊ + 1)] with N hN hN2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hN2
  have hNK : 2 / K ≤ (N : ℝ) := by
    have := Nat.le_ceil (2 / K)
    have h' : ((⌈2 / K⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN2
    push_cast at h'; linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hnpos' : (0 : ℝ) < n N := lt_of_lt_of_le (by positivity) hN
  have hnpos : 0 < n N := by exact_mod_cast hnpos'
  have hNn' : (N : ℝ) ≤ n N := by
    have : (N : ℝ) ≤ K / 2 * (N : ℝ) ^ 2 := by
      have : 1 ≤ K / 2 * N := by
        rw [div_le_iff₀ hK] at hNK; nlinarith
      nlinarith
    linarith
  have hNn : N ≤ n N := by exact_mod_cast hNn'
  have hb := rem_bound N (n N) hnpos hNn
  rw [sub_zero, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  set r := |OMA.S_mo_300569.remainder N (n N)|
  set m : ℝ := ((n N : ℕ) : ℝ) with hmdef
  have hN1' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  -- (N+1)^2 (N/m)^2 ≤ 16 / K^2
  have hq : ((N : ℝ) + 1) ^ 2 * ((N : ℝ) / m) ^ 2 ≤ 16 / K ^ 2 := by
    have h1 : ((N : ℝ) + 1) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
    have h2 : ((N : ℝ) / m) ^ 2 ≤ (2 / (K * N)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_div_iff₀ hnpos' (by positivity)]
      nlinarith
    calc ((N : ℝ) + 1) ^ 2 * ((N : ℝ) / m) ^ 2 ≤ 4 * (N : ℝ) ^ 2 * (2 / (K * N)) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 16 / K ^ 2 := by field_simp; ring
  have hm : 1 / m ≤ 2 / K * (1 / N) := by
    rw [div_le_iff₀ hnpos']
    have : (2 / K * (1 / (N : ℝ))) * m ≥ (2 / K * (1 / (N : ℝ))) * (K / 2 * (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    have e : (2 / K * (1 / (N : ℝ))) * (K / 2 * (N : ℝ) ^ 2) = N := by field_simp
    linarith
  calc (N : ℝ) * r ≤ N * ((1 + ((N : ℝ) + 1) ^ 2 * ((N : ℝ) / m) ^ 2) / (m * ((N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (1 + 16 / K ^ 2) * (1 / m) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have hNle : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
        have : (1 + 16 / K ^ 2) * (1 / m) * (m * ((N : ℝ) + 1)) = (1 + 16 / K ^ 2) * ((N : ℝ) + 1) := by
          field_simp
        rw [this]
        have h16 : 0 ≤ 16 / K ^ 2 := by positivity
        nlinarith [hq]
    _ ≤ (1 + 16 / K ^ 2) * (2 / K * (1 / N)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = C * (1 / (N : ℝ)) := by rw [hC]; ring
