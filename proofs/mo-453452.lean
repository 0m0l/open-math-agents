import OMAStatements.S_mo_453452
import Mathlib

namespace W228B

open PowerSeries

theorem coeff_pow_p {p : ℕ} [hp : Fact p.Prime] (f : PowerSeries (ZMod p)) (n : ℕ) :
    coeff n (f ^ p) = if p ∣ n then coeff (n / p) f else 0 := by
  have h1 : coeff n (f ^ p) = coeff n ((trunc (n+1) f : PowerSeries (ZMod p)) ^ p) := by
    rw [← coeff_coe_trunc_of_lt (Nat.lt_succ_self n), ← trunc_trunc_pow,
      coeff_coe_trunc_of_lt (Nat.lt_succ_self n)]
  rw [h1, ← Polynomial.coe_pow, Polynomial.coeff_coe, ← ZMod.expand_card,
    Polynomial.coeff_expand hp.out.pos]
  split_ifs with h
  · rw [coeff_trunc, if_pos]; exact Nat.lt_succ_of_le (Nat.div_le_self n p)
  · rfl

theorem coeff_S_mul {p : ℕ} [hp : Fact p.Prime] (f : PowerSeries (ZMod p)) (i : ℕ) :
    coeff i ((∑ j ∈ Finset.range p, (X : PowerSeries (ZMod p)) ^ j) * f ^ p) =
      coeff (i / p) f := by
  have hp0 : 0 < p := hp.out.pos
  rw [Finset.sum_mul, map_sum]
  simp_rw [coeff_X_pow_mul', coeff_pow_p]
  rw [Finset.sum_eq_single (i % p)]
  · have h1 : i % p ≤ i := Nat.mod_le i p
    have h2 := Nat.div_add_mod i p
    have h3 : i - i % p = p * (i / p) := by omega
    rw [if_pos h1, h3, if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp0]
  · intro j hj hji
    rw [Finset.mem_range] at hj
    split_ifs with h1 h2
    · exfalso
      obtain ⟨k, hk⟩ := h2
      have : i = j + p * k := by omega
      apply hji
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.mod_lt i hp0)) h

theorem count_formula (p : ℕ) (hp0 : 0 < p) (e : ℕ → ℝ) (M r : ℕ) (hr : r ≤ p) :
    ∑ i ∈ Finset.range (p * M + r), e (i / p) =
      p * ∑ k ∈ Finset.range M, e k + r * e M := by
  induction M generalizing r with
  | zero =>
    simp only [mul_zero, zero_add, Finset.range_zero, Finset.sum_empty]
    rw [Finset.sum_congr rfl (g := fun _ => e 0)]
    · simp
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Nat.div_eq_of_lt (by omega)]
  | succ M ih =>
    have hsplit : p * (M + 1) + r = (p * M + p) + r := by ring
    rw [hsplit, Finset.sum_range_add]
    have hp := ih p le_rfl
    rw [hp, Finset.sum_range_succ]
    have e1 : ∀ x ∈ Finset.range r, e ((p * M + p + x) / p) = e (M + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx
      congr 1
      have : p * M + p + x = x + p * (M + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (by omega)]
      ring
    rw [Finset.sum_congr rfl e1]
    simp
    ring

end W228B

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  intro p hpp f g hf _ hg
  haveI : Fact p.Prime := ⟨hpp⟩
  have hp0 : 0 < p := hpp.pos
  have hfg : f * g = (∑ j ∈ Finset.range p, (PowerSeries.X : PowerSeries (ZMod p)) ^ j) * f ^ p := by
    rw [hg]
    have : f ^ p = f * f ^ (p - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  intro a
  set e : ℕ → ℝ := fun k => if PowerSeries.coeff k f = a then 1 else 0 with he
  have he01 : ∀ k, 0 ≤ e k ∧ e k ≤ 1 := by
    intro k; simp only [he]; split_ifs <;> norm_num
  have hcnt : ∀ N, OMA.S_mo_453452.countValue (f * g) a N =
      p * OMA.S_mo_453452.countValue f a (N / p) + (N % p : ℕ) * e (N / p) := by
    intro N
    unfold OMA.S_mo_453452.countValue
    have : ∀ i ∈ Finset.range N, (if PowerSeries.coeff i (f * g) = a then (1:ℝ) else 0)
        = e (i / p) := by
      intro i _
      rw [hfg, W228B.coeff_S_mul]
    rw [Finset.sum_congr rfl this]
    have hN : N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
    conv_lhs => rw [hN]
    rw [W228B.count_formula p hp0 e (N / p) (N % p) (Nat.mod_lt N hp0).le]
  have hfa := hf a
  rw [Metric.tendsto_atTop] at hfa ⊢
  intro ε hε
  obtain ⟨M0, hM0⟩ := hfa (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * p / ε)
  refine ⟨p * (M0 + 1) + K, fun N hN => ?_⟩
  set M := N / p with hMdef
  have hMge : M0 + 1 ≤ M := by
    rw [hMdef, Nat.le_div_iff_mul_le hp0]; nlinarith
  have hMpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNK : (K:ℝ) ≤ N := by exact_mod_cast (show K ≤ N by omega)
  have hNdecomp : (N:ℝ) = p * M + (N % p : ℕ) := by
    have := (Nat.div_add_mod N p).symm
    exact_mod_cast this
  have hr : ((N % p : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.mod_lt N hp0).le
  have hr0 : (0:ℝ) ≤ ((N % p : ℕ) : ℝ) := Nat.cast_nonneg _
  have hp0r : (0:ℝ) < p := by exact_mod_cast hp0
  have hNpos : (0:ℝ) < N := by
    have : (0:ℝ) < p * M := mul_pos hp0r hMpos
    linarith
  have hA := hM0 M (by omega)
  rw [Real.dist_eq] at hA ⊢
  rw [hcnt N]
  set A := OMA.S_mo_453452.countValue f a M
  set r : ℝ := ((N % p : ℕ) : ℝ)
  have hpK : 2 * p / ε < N := lt_of_lt_of_le hK hNK
  have hpN : p / N < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hpK
    linarith
  have key : (p * A + r * e M) / N - 1 / p =
      (p * M / N) * (A / M - 1 / p) + r * (e M - 1 / p) / N := by
    field_simp
    rw [hNdecomp]
    ring
  rw [key]
  have t1 : |(p * M / N) * (A / M - 1 / p)| ≤ |A / M - 1 / p| := by
    rw [abs_mul]
    have : |(p:ℝ) * M / N| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hNpos]
      linarith
    calc |(p:ℝ) * M / N| * |A / M - 1 / p| ≤ 1 * |A / M - 1 / p| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = _ := one_mul _
  have t2 : |r * (e M - 1 / p) / N| ≤ p / N := by
    rw [abs_div, abs_of_pos hNpos, abs_mul, abs_of_nonneg hr0]
    apply div_le_div_of_nonneg_right _ hNpos.le
    have h1 : |e M - 1 / p| ≤ 1 := by
      rw [abs_le]
      have := he01 M
      have : 0 ≤ 1 / (p:ℝ) := by positivity
      have : 1 / (p:ℝ) ≤ 1 := by
        rw [div_le_one hp0r]; exact_mod_cast hp0
      constructor <;> linarith
    calc r * |e M - 1 / p| ≤ p * 1 := mul_le_mul hr h1 (abs_nonneg _) hp0r.le
      _ = p := mul_one _
  calc |(p * M / N) * (A / M - 1 / p) + r * (e M - 1 / p) / N|
      ≤ |(p * M / N) * (A / M - 1 / p)| + |r * (e M - 1 / p) / N| := abs_add_le _ _
    _ < ε := by linarith
