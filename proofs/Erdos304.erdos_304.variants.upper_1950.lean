import FormalConjectures.ErdosProblems.«304»

/- Erdős 1950: N(b) ≪ log b / log log b.
Every x < n! with c > 0 is a sum of at most n distinct unit fractions y⁻¹
with y ≤ c * n! and c * n! ≤ y * x (divide x by n and induct).
For 1 ≤ a < b ≤ n!, write a * n! = q * b + r and expand q / n! (c = 1)
and r / (b * n!) (c = b) to get at most 2 * n distinct unit fractions
(denominators ≤ n! from q, > n! from r). For L = log (log b) ≥ 1,
n = ⌈2 * e * log b / L⌉₊ satisfies b ≤ n! via pow_div_factorial_le_exp. -/

open Filter Real Finset Erdos304

private lemma unit_sum (n c : ℕ) (hc : 0 < c) : ∀ x < n.factorial,
    ∃ T : Finset ℕ, T.card ≤ n ∧
      (∀ y ∈ T, c * n.factorial ≤ y * x ∧ y ≤ c * n.factorial) ∧
      ∑ y ∈ T, (y : ℚ)⁻¹ = (x : ℚ) / (c * n.factorial) := by
  induction n with
  | zero => exact fun x hx => ⟨∅, by simp, by simp, by simp [show x = 0 by simpa using hx]⟩
  | succ n ih =>
    intro x hx
    have hfac := Nat.factorial_succ n
    set q := x / (n + 1)
    set r := x % (n + 1)
    obtain ⟨T, hcard, hT, hsum⟩ := ih q (Nat.div_lt_of_lt_mul (hfac ▸ hx))
    have hdm : (n + 1) * q + r = x := Nat.div_add_mod x (n + 1)
    have hr : r < n + 1 := Nat.mod_lt x (Nat.succ_pos n)
    have hT' : ∀ y ∈ T, c * (n + 1).factorial ≤ y * x ∧ y ≤ c * (n + 1).factorial := fun y hy =>
      ⟨by rw [hfac, ← hdm]; nlinarith [(hT y hy).1],
       (hT y hy).2.trans (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.le_succ n)))⟩
    rcases eq_or_ne r 0 with h0 | h0
    · refine ⟨T, hcard.trans (Nat.le_succ n), hT', ?_⟩
      rw [hsum, hfac, show (x : ℚ) = (n + 1) * q by exact_mod_cast (show x = (n + 1) * q by omega)]
      push_cast; field_simp
    · have hrpos := Nat.pos_of_ne_zero h0
      have hdvd : r ∣ c * (n + 1).factorial :=
        dvd_mul_of_dvd_right (Nat.dvd_factorial hrpos hr.le) c
      set y₀ := c * (n + 1).factorial / r
      have hy₀r : y₀ * r = c * (n + 1).factorial := Nat.div_mul_cancel hdvd
      have hnot : y₀ ∉ T := fun h => by
        have h1 : y₀ * r = c * ((n + 1) * n.factorial) := hfac ▸ hy₀r
        nlinarith [(hT y₀ h).2, mul_pos hc (Nat.factorial_pos n)]
      refine ⟨insert y₀ T, by rw [card_insert_of_notMem hnot]; omega, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact ⟨by rw [← hy₀r]; exact Nat.mul_le_mul_left _ (Nat.mod_le x (n + 1)), Nat.div_le_self _ _⟩
        · exact hT' y hy
      · rw [sum_insert hnot, hsum, Nat.cast_div hdvd (by positivity), inv_div, hfac,
          show (x : ℚ) = (n + 1) * q + r by exact_mod_cast hdm.symm]
        push_cast; field_simp; ring

theorem OMA.solution : type_of% @Erdos304.erdos_304.variants.upper_1950 := by
  have hlim : Tendsto (fun b : ℕ => log (log b)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine Asymptotics.IsBigO.of_bound (8 * exp 1) ?_
  filter_upwards [hlim.eventually_ge_atTop 1, eventually_ge_atTop 2] with b hL hb2
  set ℓ := log b
  set L := log ℓ
  have hℓ0 := log_natCast_nonneg b
  have hℓ1 : 1 < ℓ := lt_of_not_ge fun h => by linarith [log_nonpos hℓ0 h]
  have hLpos : 0 < L := by linarith
  have hℓL : L ≤ ℓ := by linarith [log_le_sub_one_of_pos (by linarith : 0 < ℓ)]
  have he2 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hlogL : log L ≤ L / 2 := by
    have h1 := log_le_sub_one_of_pos (div_pos hLpos (exp_pos 1))
    rw [log_div hLpos.ne' (exp_pos 1).ne', log_exp] at h1
    linarith [div_le_div_of_nonneg_left hLpos.le two_pos he2]
  set x := 2 * exp 1 * ℓ / L
  have hx := div_mul_cancel₀ (2 * exp 1 * ℓ) hLpos.ne'
  have hx1 : 1 ≤ x := by nlinarith
  set n := ⌈x⌉₊
  have hxn : x ≤ n := Nat.le_ceil x
  have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb0 : 0 < b := by omega
  have hbn : b ≤ n.factorial := by
    have hlog : L / 2 ≤ log (ℓ / L) := by
      rw [log_div (by linarith) hLpos.ne']; linarith
    have hle : ℓ / L ≤ n / exp 1 := by
      rw [div_le_div_iff₀ hLpos (exp_pos 1)]; nlinarith
    exact_mod_cast show (b : ℝ) ≤ n.factorial from calc
      (b : ℝ) = exp ℓ := (exp_log (by positivity)).symm
      _ ≤ exp (n * log (ℓ / L)) := exp_le_exp.mpr (by nlinarith)
      _ = (ℓ / L) ^ n := by rw [exp_nat_mul, exp_log (by positivity)]
      _ ≤ (n / exp 1) ^ n := pow_le_pow_left₀ (by positivity) hle n
      _ ≤ n.factorial := by
        have h := pow_div_factorial_le_exp (n : ℝ) (by positivity) n
        rw [div_pow, ← exp_nat_mul, mul_one, div_le_iff₀ (exp_pos _)]
        rw [div_le_iff₀ (by positivity)] at h; linarith
  have hto : smallestCollectionTo b ≤ 2 * n := by
    refine csSup_le' ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_Ico] at ha
    set M := n.factorial
    have hMpos : 0 < M := Nat.factorial_pos n
    set q := a * M / b
    set r := a * M % b
    have hdm : b * q + r = a * M := Nat.div_add_mod (a * M) b
    have hr : r < b := Nat.mod_lt (a * M) hb0
    have hqM : q < M := (Nat.div_lt_iff_lt_mul hb0).mpr (by nlinarith)
    obtain ⟨T1, hc1, hT1, hs1⟩ := unit_sum n 1 one_pos q hqM
    obtain ⟨T2, hc2, hT2, hs2⟩ := unit_sum n b hb0 r (hr.trans_le hbn)
    have hT1' : ∀ y ∈ T1, 1 < y ∧ y ≤ M := fun y hy =>
      ⟨by have : 1 * M ≤ y * q := (hT1 y hy).1; nlinarith,
       by have : y ≤ 1 * M := (hT1 y hy).2; linarith⟩
    have hT2' : ∀ y ∈ T2, M < y := fun y hy => by
      have : b * M ≤ y * r := (hT2 y hy).1; nlinarith
    have hdisj : Disjoint T1 T2 := disjoint_left.mpr fun y h1 h2 =>
      not_lt_of_ge (hT1' y h1).2 (hT2' y h2)
    have hmem : (T1 ∪ T2).card ∈ unitFractionExpressible a b := by
      refine ⟨T1 ∪ T2, rfl, fun y hy => ?_, ?_⟩
      · rcases mem_union.mp hy with h | h
        · exact (hT1' y h).1
        · have := hT2' y h; omega
      · rw [sum_union hdisj, hs1, hs2]
        have hdmQ : (b : ℚ) * q + r = a * M := by exact_mod_cast hdm
        push_cast; field_simp; linarith
    exact (Nat.sInf_le hmem).trans ((card_union_le T1 T2).trans (by omega))
  rw [Real.norm_natCast, norm_of_nonneg (div_nonneg hℓ0 hLpos.le)]
  have : 8 * exp 1 * (ℓ / L) = 4 * x := by rw [← mul_div_assoc]; dsimp [x]; ring
  linarith [show (smallestCollectionTo b : ℝ) ≤ 2 * n by exact_mod_cast hto]
