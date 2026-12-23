import OMAReductions.R_wpc_separating_words_R1

/-!
# Proof of `wpc-separating-words.R1.H1`

Any two binary words `u, v : List Bool` of equal length `n ≥ 2` with distinct Hamming weights
(`u.count true ≠ v.count true`) can be separated by a DFA with at most `10 * Real.log n` states.

## Proof outline
1. **Cyclic modular counter DFA**: For `m ≥ 1` and `r : Fin m`, the `m`-state DFA counting `true`
   symbols modulo `m` accepts `w` iff `w.count true % m = r.val`. Hence if
   `u.count true % m ≠ v.count true % m`, then `sep u v ≤ m`.
2. **Elementary lower bound on `lcm(1, ..., 2k + 1)`**: Using the exact rational identity
   `∑_{j=0}^b (-1)^j * C(b, j) / (a + j + 1) = 1 / ((a + b + 1) * C(a + b, a))`
   (proved by induction on `b` in `ℚ`) at `a = b = k`, multiplying by `L = lcm(1, ..., 2k + 1)`
   yields a positive integer, whence `(2k + 1) * C(2k, k) ≤ L`. Combined with
   `4^k = ∑_{j=0}^{2k} C(2k, j) ≤ (2k + 1) * C(2k, k)`, we obtain `4^k ≤ lcm(1, ..., 2k + 1)`.
3. **Small non-divisor**: Setting `k := Nat.log 2 n + 1` gives
   `0 < |u.count true - v.count true| ≤ n < 2^k ≤ 4^k ≤ lcm(1, ..., 2k + 1)`, so some
   `m ∈ [1, 2k + 1]` fails to divide `|u.count true - v.count true|`. Thus
   `u.count true % m ≠ v.count true % m`, giving
   `sep u v ≤ m ≤ 2 * Nat.log 2 n + 3 ≤ 10 * Real.log n`.
-/

namespace OMA.Proof_wpc_separating_words_R1_H1

/-- Cyclic counter DFA with `m` states that increments modulo `m` on `true`, stays fixed on
`false`, starts at `0`, and accepts at state `r`. -/
private def countModDFA (m : ℕ) (hm : 0 < m) (r : Fin m) : DFA Bool (Fin m) where
  step q b := if b then ⟨(q.val + 1) % m, Nat.mod_lt _ hm⟩ else q
  start := ⟨0, hm⟩
  accept := {r}

private lemma countModDFA_evalFrom (m : ℕ) (hm : 0 < m) (r : Fin m) :
    ∀ (w : List Bool) (q : Fin m),
      ((countModDFA m hm r).evalFrom q w).val = (q.val + w.count true) % m := by
  intro w
  induction w with
  | nil =>
    intro q
    simp [DFA.evalFrom, Nat.mod_eq_of_lt q.isLt]
  | cons b ws ih =>
    intro q
    change ((countModDFA m hm r).evalFrom ((countModDFA m hm r).step q b) ws).val = _
    rw [ih]
    cases b with
    | false =>
      simp [countModDFA]
    | true =>
      simp only [countModDFA, ↓reduceIte, List.count_cons_self]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega

private lemma sep_le_of_count_mod_ne {u v : List Bool} {m : ℕ} (hm : 0 < m)
    (hmod : u.count true % m ≠ v.count true % m) :
    OMA.S_wpc_separating_words.sep u v ≤ m := by
  apply Nat.sInf_le
  refine ⟨countModDFA m hm ⟨u.count true % m, Nat.mod_lt _ hm⟩, ?_⟩
  have hu : u ∈ (countModDFA m hm ⟨u.count true % m, Nat.mod_lt _ hm⟩).accepts := by
    change (countModDFA m hm ⟨u.count true % m, Nat.mod_lt _ hm⟩).eval u = _
    apply Fin.ext
    simpa [DFA.eval, countModDFA] using
      countModDFA_evalFrom m hm ⟨u.count true % m, Nat.mod_lt _ hm⟩ u ⟨0, hm⟩
  have hv : v ∉ (countModDFA m hm ⟨u.count true % m, Nat.mod_lt _ hm⟩).accepts := by
    intro hmem
    have hv_eq : ((countModDFA m hm ⟨u.count true % m, Nat.mod_lt _ hm⟩).eval v).val =
        u.count true % m := congrArg Fin.val hmem
    have hv_eval : ((countModDFA m hm ⟨u.count true % m, Nat.mod_lt _ hm⟩).eval v).val =
        v.count true % m := by
      simpa [DFA.eval, countModDFA] using
        countModDFA_evalFrom m hm ⟨u.count true % m, Nat.mod_lt _ hm⟩ v ⟨0, hm⟩
    exact hmod (hv_eq.symm.trans hv_eval)
  exact ⟨fun _ => hv, fun _ => hu⟩

private lemma succ_mul_choose : ∀ (n k : ℕ),
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by decide
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have ih1 := succ_mul_choose n k
    have ih2 := succ_mul_choose n (k + 1)
    have hrec : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
      Nat.choose_succ_succ n k
    calc
      (n + 2) * (n + 1).choose (k + 1)
          = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
            rw [hrec]; ring
      _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by
            ring
      _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
            (n + 1).choose (k + 1) := by
            rw [ih1, ih2]
      _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring
      _ = (n + 2).choose (k + 2) * (k + 2) := by
            rw [Nat.choose_succ_succ (n + 1) (k + 1)]

/-- Alternating rational sum corresponding to the Beta integral `∫₀¹ x^a (1 - x)^b dx`. -/
private def betaSum (a b : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (b + 1), ((-1 : ℚ) ^ j * (b.choose j : ℚ)) / ((a + j + 1 : ℕ) : ℚ)

private lemma betaSum_succ (a b : ℕ) :
    betaSum a (b + 1) = betaSum a b - betaSum (a + 1) b := by
  unfold betaSum
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ j ∈ Finset.range (b + 1),
        ((-1 : ℚ) ^ (j + 1) * ((b + 1).choose (j + 1) : ℚ)) / ((a + (j + 1) + 1 : ℕ) : ℚ) =
      (∑ j ∈ Finset.range (b + 1),
        ((-1 : ℚ) ^ (j + 1) * (b.choose (j + 1) : ℚ)) / ((a + (j + 1) + 1 : ℕ) : ℚ)) -
      (∑ j ∈ Finset.range (b + 1),
        ((-1 : ℚ) ^ j * (b.choose j : ℚ)) / ((a + 1 + j + 1 : ℕ) : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    have hd : ((a + (j + 1) + 1 : ℕ) : ℚ) = ((a + 1 + j + 1 : ℕ) : ℚ) := by
      congr 1; omega
    rw [hd]
    ring
  rw [hsplit]
  have hlast :
      ∑ j ∈ Finset.range (b + 1),
        ((-1 : ℚ) ^ (j + 1) * (b.choose (j + 1) : ℚ)) / ((a + (j + 1) + 1 : ℕ) : ℚ) =
      ∑ j ∈ Finset.range b,
        ((-1 : ℚ) ^ (j + 1) * (b.choose (j + 1) : ℚ)) / ((a + (j + 1) + 1 : ℕ) : ℚ) := by
    rw [Finset.sum_range_succ]
    simp
  rw [hlast]
  have hbase :
      ∑ j ∈ Finset.range (b + 1),
        ((-1 : ℚ) ^ j * (b.choose j : ℚ)) / ((a + j + 1 : ℕ) : ℚ) =
      (∑ j ∈ Finset.range b,
        ((-1 : ℚ) ^ (j + 1) * (b.choose (j + 1) : ℚ)) / ((a + (j + 1) + 1 : ℕ) : ℚ)) +
      ((-1 : ℚ) ^ 0 * (b.choose 0 : ℚ)) / ((a + 0 + 1 : ℕ) : ℚ) := by
    rw [Finset.sum_range_succ']
  rw [hbase]
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, add_zero]
  ring

private lemma betaSum_eq (b : ℕ) :
    ∀ a : ℕ, betaSum a b = 1 / (((a + b + 1 : ℕ) : ℚ) * ((a + b).choose a : ℚ)) := by
  induction b with
  | zero =>
    intro a
    simp [betaSum]
  | succ b ih =>
    intro a
    rw [betaSum_succ, ih a, ih (a + 1)]
    have h1 : (a + 1) * (a + b + 1).choose (a + 1) = (a + b + 1) * (a + b).choose a := by
      have h := succ_mul_choose (a + b) a
      linarith
    have h2 : (b + 1) * (a + b + 1).choose a = (a + b + 1) * (a + b).choose a := by
      have hsym1 : (a + b + 1).choose a = (a + b + 1).choose (b + 1) := by
        rw [← Nat.choose_symm (by omega : a ≤ a + b + 1)]
        congr 1; omega
      have hsym2 : (a + b).choose a = (a + b).choose b := by
        rw [← Nat.choose_symm (by omega : a ≤ a + b)]
        congr 1; omega
      rw [hsym1, hsym2]
      have h := succ_mul_choose (a + b) b
      linarith
    have h1q : ((a : ℚ) + 1) * ((a + b + 1).choose (a + 1) : ℚ) =
        ((a : ℚ) + b + 1) * ((a + b).choose a : ℚ) := by
      exact_mod_cast h1
    have h2q : ((b : ℚ) + 1) * ((a + b + 1).choose a : ℚ) =
        ((a : ℚ) + b + 1) * ((a + b).choose a : ℚ) := by
      exact_mod_cast h2
    have hC1 : ((a + b + 1).choose (a + 1) : ℚ) =
        ((a : ℚ) + b + 1) * ((a + b).choose a : ℚ) / ((a : ℚ) + 1) :=
      (eq_div_iff (by positivity)).mpr (by linarith)
    have hC2 : ((a + b + 1).choose a : ℚ) =
        ((a : ℚ) + b + 1) * ((a + b).choose a : ℚ) / ((b : ℚ) + 1) :=
      (eq_div_iff (by positivity)).mpr (by linarith)
    have hidx1 : a + 1 + b = a + b + 1 := by omega
    have hidx2 : a + (b + 1) = a + b + 1 := by omega
    rw [hidx1, hidx2, hC1, hC2]
    have hc0 : ((a + b).choose a : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    push_cast
    field_simp
    ring

private lemma four_pow_le_lcm_Icc (k : ℕ) :
    4 ^ k ≤ (Finset.Icc 1 (2 * k + 1)).lcm id := by
  set L : ℕ := (Finset.Icc 1 (2 * k + 1)).lcm id
  have hL_pos : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨x, hx, hx0⟩
    simp only [Finset.mem_Icc, id_eq] at hx hx0
    omega
  let Z : ℤ := ∑ j ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((L / (k + j + 1) : ℕ) : ℤ)
  have hZ_eq : (Z : ℚ) = (L : ℚ) * betaSum k k := by
    simp only [Z, betaSum, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    have hdvd : k + j + 1 ∣ L :=
      Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hmul : (k + j + 1) * (L / (k + j + 1)) = L := Nat.mul_div_cancel' hdvd
    have hmul_q : ((k + j + 1 : ℕ) : ℚ) * ((L / (k + j + 1) : ℕ) : ℚ) = (L : ℚ) := by
      exact_mod_cast hmul
    have hne : ((k + j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [← hmul_q]
    field_simp
  have hbeta : betaSum k k = 1 / (((2 * k + 1 : ℕ) : ℚ) * ((2 * k).choose k : ℚ)) := by
    have h := betaSum_eq k k
    have h2k : k + k = 2 * k := by omega
    simpa [h2k] using h
  have hZ_val : (Z : ℚ) = (L : ℚ) / (((2 * k + 1 : ℕ) : ℚ) * ((2 * k).choose k : ℚ)) := by
    rw [hZ_eq, hbeta, mul_one_div]
  have hden_pos : (0 : ℚ) < ((2 * k + 1 : ℕ) : ℚ) * ((2 * k).choose k : ℚ) := by
    have hc : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
    positivity
  have hZ_pos : (0 : ℚ) < (Z : ℚ) := by
    rw [hZ_val]
    exact div_pos (Nat.cast_pos.mpr hL_pos) hden_pos
  have hZ_ge_one : (1 : ℚ) ≤ (Z : ℚ) := by
    have hZ_int_pos : (0 : ℤ) < Z := Int.cast_pos.mp hZ_pos
    exact_mod_cast hZ_int_pos
  have hchoose_le_L : (2 * k + 1) * (2 * k).choose k ≤ L := by
    have hq : ((2 * k + 1 : ℕ) : ℚ) * ((2 * k).choose k : ℚ) ≤ (L : ℚ) := by
      rw [hZ_val, one_le_div hden_pos] at hZ_ge_one
      exact hZ_ge_one
    exact_mod_cast hq
  have hfour_le : 4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := by
    calc
      4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      _ = ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j := (Nat.sum_range_choose (2 * k)).symm
      _ ≤ ∑ _j ∈ Finset.range (2 * k + 1), (2 * k).choose k := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa [Nat.mul_div_right k (by decide : 0 < 2)] using Nat.choose_le_middle j (2 * k)
      _ = (2 * k + 1) * (2 * k).choose k := by simp
  exact le_trans hfour_le hchoose_le_L

private lemma exists_small_nondivisor {n d : ℕ} (hd_pos : 0 < d) (hd_le : d ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * Nat.log 2 n + 3 ∧ ¬ (m ∣ d) := by
  set k : ℕ := Nat.log 2 n + 1
  have hd_lt_L : d < (Finset.Icc 1 (2 * k + 1)).lcm id := by
    calc
      d ≤ n := hd_le
      _ < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      _ ≤ 4 ^ k := Nat.pow_le_pow_left (by decide : 2 ≤ 4) k
      _ ≤ (Finset.Icc 1 (2 * k + 1)).lcm id := four_pow_le_lcm_Icc k
  have hnot_lcm : ¬ ((Finset.Icc 1 (2 * k + 1)).lcm id ∣ d) := by
    intro hdvd
    exact absurd (Nat.le_of_dvd hd_pos hdvd) (not_le.mpr hd_lt_L)
  have hex : ∃ m ∈ Finset.Icc 1 (2 * k + 1), ¬ (m ∣ d) := by
    by_contra hall
    exact hnot_lcm (Finset.lcm_dvd fun m hm => Classical.byContradiction fun h => hall ⟨m, hm, h⟩)
  rcases hex with ⟨m, hm, hndvd⟩
  rw [Finset.mem_Icc] at hm
  exact ⟨m, hm.1, by omega, hndvd⟩

private lemma bound_two_log2_add_three {n : ℕ} (hn : 2 ≤ n) :
    (2 * (Nat.log 2 n : ℝ) + 3) ≤ 10 * Real.log (n : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h
      linarith
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at h
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith
    have h3 : Real.log (Real.exp (1 / 2 : ℝ)) ≤ Real.log 2 :=
      Real.log_le_log hpos h2
    rwa [Real.log_exp] at h3
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hn
  have hpow : ((2 : ℕ) ^ Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hpow_log : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.log (((2 : ℕ) ^ Nat.log 2 n : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow
    simpa [Nat.cast_pow, Real.log_pow] using h1
  have hlog_nat : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hmul : (Nat.log 2 n : ℝ) * (1 / 2) ≤ (Nat.log 2 n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    linarith
  linarith

end OMA.Proof_wpc_separating_words_R1_H1

theorem OMA.solution : OMA.R_wpc_separating_words_R1.H1 := by
  refine ⟨10, fun n hn u v hu hv hne => ?_⟩
  have hu_le : u.count true ≤ n := hu ▸ List.count_le_length
  have hv_le : v.count true ≤ n := hv ▸ List.count_le_length
  set d : ℕ := max (u.count true) (v.count true) - min (u.count true) (v.count true)
  have hd_pos : 0 < d := by
    dsimp [d]
    omega
  have hd_le : d ≤ n := by
    dsimp [d]
    omega
  rcases OMA.Proof_wpc_separating_words_R1_H1.exists_small_nondivisor hd_pos hd_le with
    ⟨m, hm_ge, hm_le, hndvd⟩
  have hmod : u.count true % m ≠ v.count true % m := by
    intro hmod_eq
    apply hndvd
    dsimp [d]
    rcases le_total (u.count true) (v.count true) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
      exact (Nat.modEq_iff_dvd' hle).mp hmod_eq
    · rw [max_eq_left hle, min_eq_right hle]
      exact (Nat.modEq_iff_dvd' hle).mp hmod_eq.symm
  have hsep : OMA.S_wpc_separating_words.sep u v ≤ m :=
    OMA.Proof_wpc_separating_words_R1_H1.sep_le_of_count_mod_ne (by omega) hmod
  have hsep_real : (OMA.S_wpc_separating_words.sep u v : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) + 3 := by
    exact_mod_cast le_trans hsep hm_le
  exact le_trans hsep_real (OMA.Proof_wpc_separating_words_R1_H1.bound_two_log2_add_three hn)
