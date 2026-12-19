import OMAStatements.S_mo_212062
import Mathlib

open Filter

namespace MO212062

private def a (n : ℕ) : ℕ :=
  n + ∑ m ∈ Finset.Icc 1 n, (n / 2 ^ m).descFactorial m

private lemma descFactorial_mono_left {x y m : ℕ} (h : x ≤ y) :
    x.descFactorial m ≤ y.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h m) ih

private lemma a_strictMono : StrictMono a := by
  intro n₁ n₂ hlt
  unfold a
  have hsum :
      ∑ m ∈ Finset.Icc 1 n₁, (n₁ / 2 ^ m).descFactorial m ≤
        ∑ m ∈ Finset.Icc 1 n₂, (n₂ / 2 ^ m).descFactorial m := by
    calc
      ∑ m ∈ Finset.Icc 1 n₁, (n₁ / 2 ^ m).descFactorial m
          ≤ ∑ m ∈ Finset.Icc 1 n₁, (n₂ / 2 ^ m).descFactorial m := by
            apply Finset.sum_le_sum
            intro m _
            exact descFactorial_mono_left (Nat.div_le_div_right hlt.le)
      _ ≤ ∑ m ∈ Finset.Icc 1 n₂, (n₂ / 2 ^ m).descFactorial m := by
            apply Finset.sum_le_sum_of_subset
            intro m hm
            simp only [Finset.mem_Icc] at hm ⊢
            exact ⟨hm.1, hm.2.trans hlt.le⟩
  omega

private lemma pow_sub_le_descFactorial (q m : ℕ) :
    (q - (m - 1)) ^ m ≤ q.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have hsub : q - m ≤ q - (m - 1) := Nat.sub_le_sub_left (Nat.sub_le m 1) q
    have hpow : (q - m) ^ m ≤ (q - (m - 1)) ^ m := Nat.pow_le_pow_left hsub m
    exact Nat.mul_le_mul_left (q - m) (hpow.trans ih)

private lemma a_superpoly (k : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ k < a n := by
  let L : ℕ := 2 ^ (k + 1)
  have hL_pos : 0 < L := by positivity
  let N : ℕ := max (L * (2 * k + 1)) ((2 * L) ^ (k + 1) + 1)
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : L * (2 * k + 1) ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : (2 * L) ^ (k + 1) < n := by
    have := le_trans (le_max_right _ _) hn
    omega
  have hk_le_n : k + 1 ≤ n := by
    have h2 : 2 * k + 1 ≤ L * (2 * k + 1) := Nat.le_mul_of_pos_left _ hL_pos
    omega
  let q : ℕ := n / L
  have hq : 2 * k + 1 ≤ q := (Nat.le_div_iff_mul_le hL_pos).mpr (by simpa [mul_comm] using hn1)
  have hmul : n ≤ 2 * L * (q - k) := by
    have hdiv : n < L * (q + 1) := by
      have := Nat.lt_mul_div_succ n hL_pos
      simpa [q, mul_comm] using this
    have h2q : q + 1 ≤ 2 * (q - k) := by omega
    calc
      n ≤ L * (q + 1) := hdiv.le
      _ ≤ L * (2 * (q - k)) := Nat.mul_le_mul_left L h2q
      _ = 2 * L * (q - k) := by ring
  have hpow_lt : n ^ k < (q - k) ^ (k + 1) := by
    have hpos : 0 < (2 * L) ^ (k + 1) := by positivity
    have h1 : (2 * L) ^ (k + 1) * n ^ k < n * n ^ k := by
      exact Nat.mul_lt_mul_of_pos_right hn2 (Nat.pow_pos (by omega))
    have h2 : n * n ^ k = n ^ (k + 1) := by rw [pow_succ']
    have h3 : n ^ (k + 1) ≤ (2 * L * (q - k)) ^ (k + 1) := Nat.pow_le_pow_left hmul (k + 1)
    have h4 : (2 * L * (q - k)) ^ (k + 1) = (2 * L) ^ (k + 1) * (q - k) ^ (k + 1) := by
      rw [mul_pow]
    have h5 : (2 * L) ^ (k + 1) * n ^ k < (2 * L) ^ (k + 1) * (q - k) ^ (k + 1) := by
      omega
    exact Nat.lt_of_mul_lt_mul_left h5
  have hdesc : (q - k) ^ (k + 1) ≤ q.descFactorial (k + 1) := by
    simpa using pow_sub_le_descFactorial q (k + 1)
  have hmem : k + 1 ∈ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    exact ⟨Nat.succ_pos k, hk_le_n⟩
  have hterm : q.descFactorial (k + 1) ≤ ∑ m ∈ Finset.Icc 1 n, (n / 2 ^ m).descFactorial m :=
    Finset.single_le_sum (f := fun m => (n / 2 ^ m).descFactorial m) (fun _ _ => Nat.zero_le _) hmem
  unfold a
  omega

private lemma cube_le_two_pow : ∀ k : ℕ, 10 ≤ k → k ^ 3 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ' 2 k]
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by
        nlinarith
      nlinarith
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private lemma descFactorial_le_pow (q m : ℕ) : q.descFactorial m ≤ q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le q m) ih

private lemma a_lt_two_pow_log {n : ℕ} (hk : 10 ≤ Nat.log 2 n) :
    a n < 2 ^ ((Nat.log 2 n + 1) ^ 2) := by
  set k := Nat.log 2 n
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    simp [k] at hk
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hsum_eq :
      ∑ m ∈ Finset.Icc 1 n, (n / 2 ^ m).descFactorial m =
        ∑ m ∈ Finset.Icc 1 k, (n / 2 ^ m).descFactorial m := by
    have hk_le_n : k ≤ n := Nat.log_le_self 2 n
    symm
    apply Finset.sum_subset
    · intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      exact ⟨hm.1, hm.2.trans hk_le_n⟩
    · intro m hm hnot
      simp only [Finset.mem_Icc] at hm hnot
      have hm_gt : k + 1 ≤ m := by omega
      have h2m : n < 2 ^ m := lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by norm_num) hm_gt)
      rw [Nat.div_eq_of_lt h2m]
      exact Nat.descFactorial_eq_zero_iff_lt.mpr hm.1
  have hsum_le :
      ∑ m ∈ Finset.Icc 1 k, (n / 2 ^ m).descFactorial m ≤ k * 2 ^ ((k + 1) * k) := by
    have hterm : ∀ m ∈ Finset.Icc 1 k, (n / 2 ^ m).descFactorial m ≤ 2 ^ ((k + 1) * k) := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      calc
        (n / 2 ^ m).descFactorial m ≤ (n / 2 ^ m) ^ m := descFactorial_le_pow _ _
        _ ≤ n ^ m := Nat.pow_le_pow_left (Nat.div_le_self _ _) m
        _ ≤ (2 ^ (k + 1)) ^ m := Nat.pow_le_pow_left hn_lt.le m
        _ = 2 ^ ((k + 1) * m) := by rw [← pow_mul]
        _ ≤ 2 ^ ((k + 1) * k) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm.2)
    calc
      ∑ m ∈ Finset.Icc 1 k, (n / 2 ^ m).descFactorial m
          ≤ ∑ _m ∈ Finset.Icc 1 k, 2 ^ ((k + 1) * k) := Finset.sum_le_sum hterm
      _ = (Finset.Icc 1 k).card * 2 ^ ((k + 1) * k) := by rw [Finset.sum_const, smul_eq_mul]
      _ = k * 2 ^ ((k + 1) * k) := by simp
  have hk_lt_pow : k < 2 ^ k := Nat.lt_two_pow_self
  have hpart1 : n < 2 ^ (k * k + 2 * k) := by
    have hexp : k + 1 ≤ k * k + 2 * k := by nlinarith
    exact lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by norm_num) hexp)
  have hpart2 : k * 2 ^ ((k + 1) * k) ≤ 2 ^ (k * k + 2 * k) := by
    calc
      k * 2 ^ ((k + 1) * k) ≤ 2 ^ k * 2 ^ ((k + 1) * k) :=
        Nat.mul_le_mul_right _ hk_lt_pow.le
      _ = 2 ^ (k + (k + 1) * k) := by rw [← pow_add]
      _ = 2 ^ (k * k + 2 * k) := by congr 1; ring
  have hpow_eq : 2 ^ (k * k + 2 * k) + 2 ^ (k * k + 2 * k) = 2 ^ ((k + 1) ^ 2) := by
    have hexp : (k + 1) ^ 2 = (k * k + 2 * k) + 1 := by ring
    rw [hexp, pow_succ, mul_two]
  unfold a
  rw [hsum_eq]
  omega

private lemma a_subexp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (a n : ℝ) < (1 + ε) ^ n := by
  let r : ℕ := Nat.ceil (1 / ε) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have h2_le : (2 : ℝ) ≤ (1 + ε) ^ r := by
    have hr_ge : (1 : ℝ) / ε ≤ (r : ℝ) := by
      have hc : (1 : ℝ) / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (1 / ε) : ℝ) ≤ (r : ℝ) := by
        simp only [r, Nat.cast_add, Nat.cast_one]
        linarith
      exact hc.trans this
    have hmul : (1 : ℝ) ≤ (r : ℝ) * ε := by
      have := (div_le_iff₀ hε).mp hr_ge
      linarith
    have hbern : ∀ m : ℕ, (1 : ℝ) + (m : ℝ) * ε ≤ (1 + ε) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Nat.cast_succ]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hstep : (1 + (m : ℝ) * ε) * (1 + ε) ≤ (1 + ε) ^ m * (1 + ε) :=
          mul_le_mul_of_nonneg_right ihm (by linarith)
        have hrem : (0 : ℝ) ≤ (m : ℝ) * (ε * ε) := mul_nonneg hm0 (mul_nonneg hε.le hε.le)
        linarith
    linarith [hbern r]
  let K : ℕ := max 10 (4 * r + 4)
  rw [eventually_atTop]
  refine ⟨2 ^ K, fun n hn => ?_⟩
  have hk_ge : K ≤ Nat.log 2 n := by
    have := Nat.log_mono_right (b := 2) hn
    simpa [Nat.log_pow (by norm_num : 1 < 2)] using this
  have hk10 : 10 ≤ Nat.log 2 n := le_trans (le_max_left _ _) hk_ge
  have hk4r : 4 * r + 4 ≤ Nat.log 2 n := le_trans (le_max_right _ _) hk_ge
  set k := Nat.log 2 n
  have ha_lt : a n < 2 ^ ((k + 1) ^ 2) := a_lt_two_pow_log hk10
  have h2k_le_n : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by
    have hpos : 0 < 2 ^ K := by positivity
    omega)
  have hsq_le : (k + 1) ^ 2 ≤ n / r := by
    rw [Nat.le_div_iff_mul_le hr_pos]
    have h1 : (k + 1) ^ 2 * r ≤ k ^ 3 := by
      have : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
      have : (k + 1) ^ 2 * r ≤ (4 * r) * k ^ 2 := by nlinarith
      nlinarith
    exact h1.trans ((cube_le_two_pow k hk10).trans h2k_le_n)
  have ha_lt_div : a n < 2 ^ (n / r) :=
    lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by norm_num) hsq_le)
  have ha_real : (a n : ℝ) < (2 : ℝ) ^ (n / r) := by
    exact_mod_cast ha_lt_div
  have h1 : (2 : ℝ) ^ (n / r) ≤ ((1 + ε) ^ r) ^ (n / r) :=
    pow_le_pow_left₀ (by norm_num) h2_le (n / r)
  have h2 : ((1 + ε) ^ r) ^ (n / r) = (1 + ε) ^ (r * (n / r)) := by
    rw [← pow_mul]
  have h3 : (1 + ε) ^ (r * (n / r)) ≤ (1 + ε) ^ n :=
    pow_le_pow_right₀ (by linarith) (Nat.mul_div_le n r)
  exact lt_of_lt_of_le ha_real (h1.trans (h2.le.trans h3))

private lemma descFactorial_cast_int (q m : ℕ) :
    (q.descFactorial m : ℤ) = ∏ j ∈ Finset.range m, ((q : ℤ) - (j : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hmq : m ≤ q
    · rw [Nat.cast_sub hmq, mul_comm]
    · have hlt : q < m := by omega
      have hz : q.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have hprod0 : (∏ j ∈ Finset.range m, ((q : ℤ) - (j : ℤ))) = 0 := by
        rw [← ih, hz, Nat.cast_zero]
      simp [hprod0]

private lemma int_modEq_finset_prod {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (p : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD p]) :
    ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [ZMOD p] := by
  induction s using Finset.cons_induction with
  | empty => simp [Int.ModEq]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma descFactorial_modEq {x y m p : ℕ} (h : x ≡ y [MOD p]) :
    x.descFactorial m ≡ y.descFactorial m [MOD p] := by
  rw [← Int.natCast_modEq_iff, descFactorial_cast_int, descFactorial_cast_int]
  have hZ : (x : ℤ) ≡ (y : ℤ) [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr h
  apply int_modEq_finset_prod
  intro j _
  exact hZ.sub_right (j : ℤ)

private lemma a_eq_sum_ge {n M : ℕ} (hM : n ≤ M) :
    a n = n + ∑ m ∈ Finset.Icc 1 M, (n / 2 ^ m).descFactorial m := by
  unfold a
  congr 1
  apply Finset.sum_subset
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1, hm.2.trans hM⟩
  · intro m hm hnot
    simp only [Finset.mem_Icc] at hm hnot
    have hgt : n < m := by omega
    have h2m : n < 2 ^ m := lt_trans hgt Nat.lt_two_pow_self
    rw [Nat.div_eq_of_lt h2m]
    exact Nat.descFactorial_eq_zero_iff_lt.mpr hm.1

private lemma modEq_finset_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (p : ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD p]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD p] := by
  induction s using Finset.cons_induction with
  | empty => simp [Nat.ModEq]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma a_periodic_mod_prime {p : ℕ} (hp : p.Prime) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, a (n + t) ≡ a n [MOD p] := by
  refine ⟨p * 2 ^ p, Nat.mul_pos hp.pos (by positivity), fun n => ?_⟩
  let t : ℕ := p * 2 ^ p
  let M : ℕ := max (n + t) p
  rw [a_eq_sum_ge (le_max_left (n + t) p),
    a_eq_sum_ge (le_trans (Nat.le_add_right n t) (le_max_left (n + t) p))]
  apply Nat.ModEq.add
  · change n + p * 2 ^ p ≡ n [MOD p]
    rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  · apply modEq_finset_sum
    intro m _
    by_cases hmp : m < p
    · have hdiv : (n + t) / 2 ^ m = n / 2 ^ m + p * 2 ^ (p - m) := by
        have ht : t = p * 2 ^ (p - m) * 2 ^ m := by
          dsimp only [t]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hmp.le]
        rw [ht, Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv]
      apply descFactorial_modEq
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    · have hpm : p ≤ m := by omega
      have hdvd : p ∣ m.factorial := Nat.dvd_factorial hp.pos hpm
      have hd1 : p ∣ ((n + t) / 2 ^ m).descFactorial m := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_of_dvd_left hdvd _
      have hd2 : p ∣ (n / 2 ^ m).descFactorial m := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_of_dvd_left hdvd _
      exact (Nat.modEq_zero_iff_dvd.mpr hd1).trans (Nat.modEq_zero_iff_dvd.mpr hd2).symm

end MO212062

theorem OMA.solution : type_of% @OMA.S_mo_212062.main :=
  ⟨MO212062.a, MO212062.a_strictMono, MO212062.a_superpoly, MO212062.a_subexp,
    ⟨0, fun _ _ hp => MO212062.a_periodic_mod_prime hp⟩⟩
