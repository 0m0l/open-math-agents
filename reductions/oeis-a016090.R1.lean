import OMAStatements.S_oeis_a016090

open Filter

namespace OMA.R_oeis_a016090_R1

def H1 : Prop :=
  ∀ (m r j : ℕ), m.Prime → Nat.Coprime m 10 → r < m →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * m * ((Finset.range N).filter (fun n => OMA.S_oeis_a016090.a n % m = r)).card

def H2 : Prop :=
  ∀ (m r j : ℕ), 2 ≤ m → ¬ m.Prime → Nat.Coprime m 10 → r < m →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * m * ((Finset.range N).filter (fun n => OMA.S_oeis_a016090.a n % m = r)).card

section Helpers

open OMA.S_oeis_a016090

private lemma le_four_mul_five_pow (n : ℕ) : n ≤ 4 * 5 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hpos : 1 ≤ 5 ^ n := Nat.one_le_pow n 5 (by omega)
    rw [pow_succ]
    omega

private lemma two_pow_dvd_a (n : ℕ) : 2 ^ n ∣ a n := by
  unfold a
  have h1 : 2 ^ n ∣ 16 ^ (5 ^ n) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    exact Nat.pow_dvd_pow 2 (le_four_mul_five_pow n)
  have h2 : 2 ^ n ∣ 10 ^ n := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
    exact dvd_mul_right _ _
  have hdiv := Nat.div_add_mod (16 ^ (5 ^ n)) (10 ^ n)
  have hsub : 16 ^ (5 ^ n) % 10 ^ n = 16 ^ (5 ^ n) - 10 ^ n * (16 ^ (5 ^ n) / 10 ^ n) := by
    omega
  rw [hsub]
  exact Nat.dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

private lemma lift_five_pow {x k : ℕ} (hk : 1 ≤ k) (h : x ≡ 1 [MOD 5 ^ k]) :
    x ^ 5 ≡ 1 [MOD 5 ^ (k + 1)] := by
  have h5k_ge : 5 ≤ 5 ^ k := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hmod1 : x % 5 ^ k = 1 := by
    have := h
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 5 ^ k)] at this
    exact this
  set t : ℕ := x / 5 ^ k
  have hx : x = 1 + 5 ^ k * t := by
    have hdiv := Nat.div_add_mod x (5 ^ k)
    change x = 1 + 5 ^ k * (x / 5 ^ k)
    omega
  set Q : ℕ := t + 2 * 5 ^ k * t ^ 2 + 2 * 5 ^ (2 * k) * t ^ 3 +
    5 ^ (3 * k) * t ^ 4 + 5 ^ (4 * k - 1) * t ^ 5
  have hexp : x ^ 5 = 1 + 5 ^ (k + 1) * Q := by
    rw [hx]
    have h4k : 5 * 5 ^ (4 * k - 1) = 5 ^ (4 * k) := by
      conv_rhs => rw [show 4 * k = (4 * k - 1) + 1 by omega, pow_succ, mul_comm]
    have h2k : 5 ^ (2 * k) = 5 ^ k * 5 ^ k := by rw [← pow_add]; ring_nf
    have h3k : 5 ^ (3 * k) = 5 ^ k * 5 ^ k * 5 ^ k := by rw [← pow_add, ← pow_add]; ring_nf
    have h4k' : 5 ^ (4 * k) = 5 ^ k * 5 ^ k * 5 ^ k * 5 ^ k := by
      rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    have hkp1 : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ, mul_comm]
    simp only [Q]
    rw [hkp1]
    calc (1 + 5 ^ k * t) ^ 5
        = 1 + 5 * 5 ^ k * t + 10 * (5 ^ k) ^ 2 * t ^ 2 + 10 * (5 ^ k) ^ 3 * t ^ 3 +
          5 * (5 ^ k) ^ 4 * t ^ 4 + (5 ^ k) ^ 5 * t ^ 5 := by ring
      _ = 1 + 5 * 5 ^ k * (t + 2 * 5 ^ k * t ^ 2 + 2 * (5 ^ k * 5 ^ k) * t ^ 3 +
          (5 ^ k * 5 ^ k * 5 ^ k) * t ^ 4) +
          5 ^ k * (5 ^ k * 5 ^ k * 5 ^ k * 5 ^ k) * t ^ 5 := by ring
      _ = 1 + 5 * 5 ^ k * (t + 2 * 5 ^ k * t ^ 2 + 2 * 5 ^ (2 * k) * t ^ 3 +
          5 ^ (3 * k) * t ^ 4) + 5 ^ k * 5 ^ (4 * k) * t ^ 5 := by
          rw [h2k, h3k, h4k']
      _ = 1 + 5 * 5 ^ k * (t + 2 * 5 ^ k * t ^ 2 + 2 * 5 ^ (2 * k) * t ^ 3 +
          5 ^ (3 * k) * t ^ 4 + 5 ^ (4 * k - 1) * t ^ 5) := by
          rw [← h4k]; ring
  rw [hexp, Nat.ModEq, Nat.add_mul_mod_self_left]

private lemma pow_five_mod_five_pow (n : ℕ) : 16 ^ (5 ^ n) ≡ 1 [MOD 5 ^ (n + 1)] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 5 n, pow_mul]
    exact lift_five_pow (by omega : 1 ≤ n + 1) ih

private lemma a_mod_five_pow (n : ℕ) : a n ≡ 1 [MOD 5 ^ n] := by
  unfold a
  have h1 : 16 ^ (5 ^ n) % 10 ^ n ≡ 16 ^ (5 ^ n) [MOD 5 ^ n] := by
    have hd : 5 ^ n ∣ 10 ^ n := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
      exact dvd_mul_left _ _
    exact (Nat.mod_modEq (16 ^ (5 ^ n)) (10 ^ n)).of_dvd hd
  have h2 : 16 ^ (5 ^ n) ≡ 1 [MOD 5 ^ n] :=
    (pow_five_mod_five_pow n).of_dvd (Nat.pow_dvd_pow 5 (by omega))
  exact h1.trans h2

private lemma a_idempotent (n : ℕ) : a n ^ 2 ≡ a n [MOD 10 ^ n] := by
  have h2 : a n ^ 2 ≡ a n [MOD 2 ^ n] := by
    have hd : 2 ^ n ∣ a n := two_pow_dvd_a n
    have hsq : 2 ^ n ∣ a n ^ 2 := dvd_trans hd (dvd_pow_self _ (by omega))
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hsq, Nat.mod_eq_zero_of_dvd hd]
  have h5 : a n ^ 2 ≡ a n [MOD 5 ^ n] := by
    have h1 : a n ≡ 1 [MOD 5 ^ n] := a_mod_five_pow n
    calc a n ^ 2 ≡ 1 ^ 2 [MOD 5 ^ n] := h1.pow 2
      _ = 1 := by norm_num
      _ ≡ a n [MOD 5 ^ n] := h1.symm
  have hcop : Nat.Coprime (2 ^ n) (5 ^ n) :=
    Nat.coprime_pow_primes n n Nat.prime_two (by decide) (by omega)
  have hmul := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h5⟩
  rwa [← mul_pow, show (2 : ℕ) * 5 = 10 by norm_num] at hmul

private lemma a_trunc (n : ℕ) : a (n + 1) % 10 ^ n = a n := by
  have h2 : a (n + 1) ≡ a n [MOD 2 ^ n] := by
    have d1 : 2 ^ n ∣ a (n + 1) := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (two_pow_dvd_a (n + 1))
    have d2 : 2 ^ n ∣ a n := two_pow_dvd_a n
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd d1, Nat.mod_eq_zero_of_dvd d2]
  have h5 : a (n + 1) ≡ a n [MOD 5 ^ n] := by
    have h1 : a (n + 1) ≡ 1 [MOD 5 ^ n] :=
      (a_mod_five_pow (n + 1)).of_dvd (Nat.pow_dvd_pow 5 (by omega))
    exact h1.trans (a_mod_five_pow n).symm
  have hcop : Nat.Coprime (2 ^ n) (5 ^ n) :=
    Nat.coprime_pow_primes n n Nat.prime_two (by decide) (by omega)
  have hmul := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h5⟩
  rw [← mul_pow, show (2 : ℕ) * 5 = 10 by norm_num] at hmul
  have hlt : a n < 10 ^ n := Nat.mod_lt _ (by positivity)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmul
  exact hmul

private lemma sum_filter_card_eq (m N : ℕ) (hm : 0 < m) :
    ∑ r ∈ Finset.range m, ((Finset.range N).filter (fun n => a n % m = r)).card = N := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.range N) (t := Finset.range m)
    (f := fun n => a n % m) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hm))
  rw [Finset.card_range] at h
  exact h.symm

private lemma case_m_one (k : ℕ) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => a n % 1 = k % 1)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (1 : ℝ))) := by
  rw [show (1 : ℝ) / (1 : ℝ) = 1 by norm_num]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hf : (Finset.range N).filter (fun n => a n % 1 = k % 1) = Finset.range N :=
    Finset.filter_true_of_mem (fun _ _ => by omega)
  rw [hf, Finset.card_range]
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [div_self hne]

private lemma tendsto_of_lower_bounds {m : ℕ} (hm : 2 ≤ m)
    (hlow : ∀ r j : ℕ, r < m →
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        j * N ≤ (j + 1) * m * ((Finset.range N).filter (fun n => a n % m = r)).card)
    (r : ℕ) (hr : r < m) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => a n % m = r)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  let cut (s : ℕ) : ℕ := if hs : s < m then (hlow s j hs).choose else 0
  refine ⟨max 1 ((Finset.range m).sup cut), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  let freq (s : ℕ) : ℝ := (((Finset.range N).filter (fun n => a n % m = s)).card : ℝ) / (N : ℝ)
  have hfreq_ge : ∀ s ∈ Finset.range m,
      (j : ℝ) / (((j : ℝ) + 1) * (m : ℝ)) ≤ freq s := by
    intro s hs
    have hslt : s < m := Finset.mem_range.mp hs
    have hsup : cut s ≤ (Finset.range m).sup cut := Finset.le_sup hs
    have hNcut : (hlow s j hslt).choose ≤ N := by
      have h1 : cut s ≤ N := le_trans hsup (le_trans (le_max_right _ _) hN)
      simpa [cut, hslt] using h1
    have hnat : j * N ≤ (j + 1) * m * ((Finset.range N).filter (fun n => a n % m = s)).card :=
      (hlow s j hslt).choose_spec N hNcut
    have hreal : (j : ℝ) * (N : ℝ) ≤
        ((j : ℝ) + 1) * (m : ℝ) * (((Finset.range N).filter (fun n => a n % m = s)).card : ℝ) := by
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < ((j : ℝ) + 1) * (m : ℝ) := by positivity
    rw [div_le_div_iff₀ hden_pos hN_pos]
    linarith
  have hsum_one : ∑ s ∈ Finset.range m, freq s = 1 := by
    simp only [freq, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hnat := sum_filter_card_eq m N (by omega : 0 < m)
    have hreal : (∑ s ∈ Finset.range m,
        (((Finset.range N).filter (fun n => a n % m = s)).card : ℝ)) = (N : ℝ) := by
      exact_mod_cast hnat
    rw [hreal, mul_inv_cancel₀ hN_pos.ne']
  have hlow_r : 1 / (m : ℝ) - 1 / ((j : ℝ) + 1) ≤ freq r := by
    have h1 := hfreq_ge r (Finset.mem_range.mpr hr)
    have h2 : 1 / (m : ℝ) - 1 / ((j : ℝ) + 1) ≤ (j : ℝ) / (((j : ℝ) + 1) * (m : ℝ)) := by
      have hden_pos : (0 : ℝ) < ((j : ℝ) + 1) * (m : ℝ) := by positivity
      rw [show 1 / (m : ℝ) - 1 / ((j : ℝ) + 1) =
        ((j : ℝ) + 1 - (m : ℝ)) / (((j : ℝ) + 1) * (m : ℝ)) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    linarith
  have hhigh_r : freq r ≤ 1 / (m : ℝ) + 1 / ((j : ℝ) + 1) := by
    have hsplit : freq r + ∑ s ∈ (Finset.range m).erase r, freq s = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_range.mpr hr), hsum_one]
    have hsum_er_ge :
        (((Finset.range m).erase r).card : ℝ) * ((j : ℝ) / (((j : ℝ) + 1) * (m : ℝ))) ≤
        ∑ s ∈ (Finset.range m).erase r, freq s := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun s hs => hfreq_ge s (Finset.mem_of_mem_erase hs)
    have hcard : (((Finset.range m).erase r).card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hr), Finset.card_range]
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcard] at hsum_er_ge
    have hbound : 1 - ((m : ℝ) - 1) * ((j : ℝ) / (((j : ℝ) + 1) * (m : ℝ))) ≤
        1 / (m : ℝ) + 1 / ((j : ℝ) + 1) := by
      have hden_pos : (0 : ℝ) < ((j : ℝ) + 1) * (m : ℝ) := by positivity
      have hlhs : 1 - ((m : ℝ) - 1) * ((j : ℝ) / (((j : ℝ) + 1) * (m : ℝ))) =
          ((j : ℝ) + (m : ℝ)) / (((j : ℝ) + 1) * (m : ℝ)) := by
        field_simp [hj1_pos.ne', hm_pos.ne']
        ring
      have hrhs : 1 / (m : ℝ) + 1 / ((j : ℝ) + 1) =
          ((j : ℝ) + 1 + (m : ℝ)) / (((j : ℝ) + 1) * (m : ℝ)) := by
        field_simp [hj1_pos.ne', hm_pos.ne']
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    linarith
  rw [Real.dist_eq]
  have habs : |freq r - 1 / (m : ℝ)| ≤ 1 / ((j : ℝ) + 1) := by
    rw [abs_le]
    constructor <;> linarith
  exact lt_of_le_of_lt habs hj

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a016090.main := by
  intro h1 h2 m k hm hcop
  have _ := a_idempotent
  have _ := a_trunc
  by_cases hm1 : m = 1
  · subst hm1
    simpa using case_m_one k
  have hm2 : 2 ≤ m := by omega
  let r : ℕ := k % m
  have hr : r < m := Nat.mod_lt k (by omega)
  change Filter.Tendsto
    (fun N : ℕ => (((Finset.range N).filter (fun n => OMA.S_oeis_a016090.a n % m = r)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds (1 / (m : ℝ)))
  by_cases hp : m.Prime
  · exact tendsto_of_lower_bounds hm2 (fun s j hs => h1 m s j hp hcop hs) r hr
  · exact tendsto_of_lower_bounds hm2 (fun s j hs => h2 m s j hm2 hp hcop hs) r hr

end OMA.R_oeis_a016090_R1
