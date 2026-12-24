import OMAStatements.S_mo_156813

open Filter Asymptotics

namespace OMA.R_mo_156813_R1

def H1 : Prop :=
  ¬ ∃ (A : Set ℕ) (C : ℝ), A ⊆ Set.Ioi 0 ∧ 0 < C ∧ C ≤ 1 ∧
    (∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      C * (x : ℝ) ≤ (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ∧
      (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ≤ 10 * C * (x : ℝ)) ∧
    (∃ B : ℕ, ∀ n : ℕ, OMA.S_mo_156813.r23 A n ≤ B) ∧
    (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), ((OMA.S_mo_156813.r23 A m : ℝ) - C)) =o[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)

def H2 : Prop :=
  ¬ ∃ (A : Set ℕ) (C : ℝ), A ⊆ Set.Ioi 0 ∧ 0 < C ∧ C ≤ 1 ∧
    (∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      C * (x : ℝ) ≤ (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ∧
      (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ≤ 10 * C * (x : ℝ)) ∧
    (∀ B : ℕ, ∃ n : ℕ, B < OMA.S_mo_156813.r23 A n) ∧
    (fun n : ℕ ↦ (OMA.S_mo_156813.r23 A n : ℝ)) =o[Filter.atTop]
      (fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)) ∧
    (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), ((OMA.S_mo_156813.r23 A m : ℝ) - C)) =o[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)

section Helpers

open OMA.S_mo_156813

private noncomputable def g (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)

private noncomputable def E (A : Set ℕ) (C : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), ((r23 A m : ℝ) - C)

private lemma g_pos {n : ℕ} (hn : 2 ≤ n) : 0 < g n := by
  unfold g
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos h1
  positivity

private lemma g_le_self {n : ℕ} (hn : 3 ≤ n) : g n ≤ (n : ℝ) := by
  unfold g
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp : Real.exp 1 ≤ (n : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) hexp
  have hsqrt : (1 : ℝ) ≤ √(Real.log (n : ℝ)) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt hlog
  have hpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  calc (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log (n : ℝ))
      ≤ (n : ℝ) ^ (1 / 4 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsqrt
    _ = (n : ℝ) ^ (1 / 4 : ℝ) := div_one _
    _ ≤ (n : ℝ) := hpow

private lemma g_ge_rpow_one_eighth {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) ≤ g n := by
  unfold g
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrp_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hlog_bound : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hrp_pos
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hsqrt_bound : √(Real.log (n : ℝ)) ≤ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    calc √(Real.log (n : ℝ))
        ≤ √(4 * (n : ℝ) ^ (1 / 4 : ℝ)) := Real.sqrt_le_sqrt hlog_bound
      _ = √4 * √((n : ℝ) ^ (1 / 4 : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
      _ = 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le]; norm_num
  have hsplit : (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hs_pos : 0 < √(Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have h8_pos : 0 < (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  rw [le_div_iff₀ hs_pos]
  calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * √(Real.log (n : ℝ))
      ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * (2 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_bound (by positivity)
    _ = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by ring
    _ = (n : ℝ) ^ (1 / 4 : ℝ) := hsplit.symm

private lemma const_isLittleO_g (c : ℝ) : (fun _ : ℕ => c) =o[Filter.atTop] g := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hev := htend.eventually (eventually_ge_atTop (2 * |c| / ε))
  filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
  have hge := g_ge_rpow_one_eighth hn2
  have hgn : 0 ≤ g n := (g_pos hn2).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hgn]
  have h1 : 2 * |c| ≤ ε * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [div_le_iff₀ hε] at hn
    linarith
  nlinarith

private lemma g_div_isBigO_g {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ => g (n / k)) =O[Filter.atTop] g := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨√2, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (4 * k * k))] with n hn
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn4k : 4 * k * k ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv_ge2 : 2 ≤ n / k := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    nlinarith
  have hdiv_le : (n / k : ℕ) ≤ n := Nat.div_le_self n k
  have hdiv_sq : n ≤ (n / k) * (n / k) := by
    have hmul : n - k ≤ k * (n / k) := by
      have h1 := Nat.div_add_mod n k
      have h2 := Nat.mod_lt n (by omega : 0 < k)
      omega
    have h2k : n ≤ 2 * k * (n / k) := by
      have h1 : 2 * k ≤ n := by nlinarith
      have h2 : n ≤ 2 * (n - k) := by omega
      have h3 : 2 * (n - k) ≤ 2 * (k * (n / k)) := Nat.mul_le_mul_left 2 hmul
      linarith
    have hnk : 2 * k ≤ n / k := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
      nlinarith
    nlinarith
  have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((n / k : ℕ) : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc √(n : ℝ) ≤ √(((n / k : ℕ) : ℝ) ^ 2) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast (show n ≤ (n / k) ^ 2 by nlinarith)
      _ = ((n / k : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
  have hlog_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n / k : ℕ) : ℝ) := by
    rw [← Real.log_rpow hn_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hsqrt_le
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_log_ge : √(Real.log (n : ℝ)) / √2 ≤ √(Real.log ((n / k : ℕ) : ℝ)) := by
    have h := Real.sqrt_le_sqrt hlog_ge
    rw [show (1 / 2 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) / 2 by ring, Real.sqrt_div hlog_n_pos.le] at h
    exact h
  have hpow_le : ((n / k : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdiv_le) (by norm_num)
  have hgn_pos : 0 < g n := g_pos (by omega)
  have hgd_pos : 0 < g (n / k) := g_pos hdiv_ge2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgd_pos, abs_of_pos hgn_pos]
  unfold g
  have hden_pos : 0 < √(Real.log (n : ℝ)) / √2 := by positivity
  calc ((n / k : ℕ) : ℝ) ^ (1 / 4 : ℝ) / √(Real.log ((n / k : ℕ) : ℝ))
      ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (√(Real.log (n : ℝ)) / √2) :=
        div_le_div₀ (by positivity) hpow_le hden_pos hsqrt_log_ge
    _ = √2 * ((n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log (n : ℝ))) := by
        rw [div_div_eq_mul_div]; ring

private lemma g_pred_isBigO_g : (fun n : ℕ => g (n - 1)) =O[Filter.atTop] g := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨√2, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : n ≤ (n - 1) ^ 2 := by
    rcases Nat.exists_eq_add_of_le hn with ⟨t, rfl⟩
    have hsub : 4 + t - 1 = 3 + t := by omega
    rw [hsub]
    nlinarith
  have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc √(n : ℝ) ≤ √(((n - 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by exact_mod_cast hsq)
      _ = ((n - 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
  have hlog_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n - 1 : ℕ) : ℝ) := by
    rw [← Real.log_rpow hn_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hsqrt_le
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_log_ge : √(Real.log (n : ℝ)) / √2 ≤ √(Real.log ((n - 1 : ℕ) : ℝ)) := by
    have h := Real.sqrt_le_sqrt hlog_ge
    rw [show (1 / 2 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) / 2 by ring, Real.sqrt_div hlog_n_pos.le] at h
    exact h
  have hpow_le : ((n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Nat.sub_le n 1)) (by norm_num)
  have hgn_pos : 0 < g n := g_pos (by omega)
  have hgp_pos : 0 < g (n - 1) := g_pos (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgp_pos, abs_of_pos hgn_pos]
  unfold g
  have hden_pos : 0 < √(Real.log (n : ℝ)) / √2 := by positivity
  calc ((n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / √(Real.log ((n - 1 : ℕ) : ℝ))
      ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (√(Real.log (n : ℝ)) / √2) :=
        div_le_div₀ (by positivity) hpow_le hden_pos hsqrt_log_ge
    _ = √2 * ((n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log (n : ℝ))) := by
        rw [div_div_eq_mul_div]; ring

private lemma r23_scale_mul {A : Set ℕ} {k : ℕ} (hk : 0 < k) (q : ℕ) :
    r23 ((fun a => k * a) '' A) (k * q) = r23 A q := by
  unfold r23
  symm
  refine Set.ncard_congr (fun p _ => (k * p.1, k * p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨ha, hb, heq⟩
    refine ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
    dsimp
    nlinarith
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk h.1) (Nat.eq_of_mul_eq_mul_left hk h.2)
  · rintro ⟨x, y⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, heq⟩
    dsimp at heq
    refine ⟨(a, b), ⟨ha, hb, ?_⟩, rfl⟩
    have : k * (2 * a + 3 * b) = k * q := by nlinarith
    exact Nat.eq_of_mul_eq_mul_left hk this

private lemma r23_scale_not_dvd {A : Set ℕ} {k m : ℕ} (hnd : ¬ k ∣ m) :
    r23 ((fun a => k * a) '' A) m = 0 := by
  unfold r23
  have hempty : {p : ℕ × ℕ | p.1 ∈ (fun a => k * a) '' A ∧ p.2 ∈ (fun a => k * a) '' A ∧
      2 * p.1 + 3 * p.2 = m} = ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨a, _, rfl⟩, ⟨b, _, rfl⟩, heq⟩
    exact hnd ⟨2 * a + 3 * b, by nlinarith⟩
  rw [hempty, Set.ncard_empty]

private lemma sum_r23_scale {A : Set ℕ} {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), r23 ((fun a => k * a) '' A) m =
    ∑ q ∈ Finset.range (n / k + 1), r23 A q := by
  have h1 : ∑ m ∈ Finset.range (n + 1), r23 ((fun a => k * a) '' A) m =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m => k ∣ m), r23 ((fun a => k * a) '' A) m := by
    symm
    refine Finset.sum_filter_of_ne (fun m _ hne => ?_)
    by_contra hnd
    exact hne (r23_scale_not_dvd hnd)
  rw [h1]
  symm
  refine Finset.sum_bij (fun q _ => k * q) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, dvd_mul_right k q⟩
    have hle : q ≤ n / k := by omega
    have hmul : k * q ≤ k * (n / k) := Nat.mul_le_mul_left k hle
    have hdiv := Nat.mul_div_le n k
    omega
  · intro q1 _ q2 _ h
    exact Nat.eq_of_mul_eq_mul_left hk h
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rcases hm.2 with ⟨q, rfl⟩
    refine ⟨q, ?_, rfl⟩
    rw [Finset.mem_range]
    have hle : q ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by linarith [hm.1])
    omega
  · intro q _
    exact (r23_scale_mul hk q).symm

private lemma homothety_counterexample {A : Set ℕ} {C : ℝ}
    (hA : A ⊆ Set.Ioi 0) (hC : 0 < C) (hE : E A C =o[Filter.atTop] g) :
    ∃ (A' : Set ℕ) (C' : ℝ), A' ⊆ Set.Ioi 0 ∧ 0 < C' ∧ C' ≤ 1 ∧ E A' C' =o[Filter.atTop] g := by
  let k : ℕ := max 1 (Nat.ceil C)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : 0 < k := by omega
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hCk : C ≤ (k : ℝ) := le_trans (Nat.le_ceil C) (by exact_mod_cast (le_max_right 1 (Nat.ceil C)))
  let A' : Set ℕ := (fun a => k * a) '' A
  let C' : ℝ := C / (k : ℝ)
  refine ⟨A', C', ?_, by positivity, (div_le_one hk_real_pos).mpr hCk, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Nat.mul_pos hk_pos (hA ha)
  · have hdiff_bound : ∀ n : ℕ, |E A' C' n - E A C (n / k)| ≤ 2 * C := by
      intro n
      have hsum_eq : (∑ m ∈ Finset.range (n + 1), (r23 A' m : ℝ)) =
          ∑ q ∈ Finset.range (n / k + 1), (r23 A q : ℝ) := by
        have h := sum_r23_scale (A := A) hk_pos n
        exact_mod_cast h
      have hE1 : E A' C' n = (∑ m ∈ Finset.range (n + 1), (r23 A' m : ℝ)) - C' * ((n : ℝ) + 1) := by
        unfold E
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      have hE2 : E A C (n / k) = (∑ q ∈ Finset.range (n / k + 1), (r23 A q : ℝ)) - C * (((n / k : ℕ) : ℝ) + 1) := by
        unfold E
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      rw [hE1, hE2, hsum_eq]
      have hval : (∑ q ∈ Finset.range (n / k + 1), (r23 A q : ℝ)) - C' * ((n : ℝ) + 1) -
          ((∑ q ∈ Finset.range (n / k + 1), (r23 A q : ℝ)) - C * (((n / k : ℕ) : ℝ) + 1)) =
          C * ((((n / k : ℕ) : ℝ) + 1) - ((n : ℝ) + 1) / (k : ℝ)) := by
        simp only [C']; field_simp [hk_real_pos.ne']; ring
      rw [hval, abs_mul, abs_of_pos hC]
      have hlo : (n : ℝ) - (k : ℝ) ≤ (k : ℝ) * ((n / k : ℕ) : ℝ) := by
        have h1 : n - k ≤ k * (n / k) := by
          have hd := Nat.div_add_mod n k
          have hm := Nat.mod_lt n hk_pos
          omega
        by_cases hkn : k ≤ n
        · have : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) * ((n / k : ℕ) : ℝ) := by exact_mod_cast h1
          rwa [Nat.cast_sub hkn] at this
        · have : (n : ℝ) - (k : ℝ) ≤ 0 := by
            have : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n ≤ k)
            linarith
          have hnn : (0 : ℝ) ≤ (k : ℝ) * ((n / k : ℕ) : ℝ) := by positivity
          linarith
      have hhi : (k : ℝ) * ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.mul_div_le n k
      have habs_q : |(((n / k : ℕ) : ℝ) + 1) - ((n : ℝ) + 1) / (k : ℝ)| ≤ 2 := by
        rw [abs_le]
        constructor
        · rw [show -2 = (-2 * (k : ℝ)) / (k : ℝ) by field_simp [hk_real_pos.ne']]
          rw [show ((n / k : ℕ) : ℝ) + 1 - ((n : ℝ) + 1) / (k : ℝ) =
            ((k : ℝ) * ((n / k : ℕ) : ℝ) + (k : ℝ) - (n : ℝ) - 1) / (k : ℝ) by
            field_simp [hk_real_pos.ne']; ring]
          apply div_le_div_of_nonneg_right _ hk_real_pos.le
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        · rw [show (2 : ℝ) = (2 * (k : ℝ)) / (k : ℝ) by field_simp [hk_real_pos.ne']]
          rw [show ((n / k : ℕ) : ℝ) + 1 - ((n : ℝ) + 1) / (k : ℝ) =
            ((k : ℝ) * ((n / k : ℕ) : ℝ) + (k : ℝ) - (n : ℝ) - 1) / (k : ℝ) by
            field_simp [hk_real_pos.ne']; ring]
          apply div_le_div_of_nonneg_right _ hk_real_pos.le
          linarith
      nlinarith
    have htend_div : Tendsto (fun n : ℕ => n / k) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨k * b, fun n hn => (Nat.le_div_iff_mul_le hk_pos).mpr (by linarith)⟩
    have hE_comp : (fun n : ℕ => E A C (n / k)) =o[Filter.atTop] (fun n : ℕ => g (n / k)) :=
      hE.comp_tendsto htend_div
    have hE_div : (fun n : ℕ => E A C (n / k)) =o[Filter.atTop] g :=
      hE_comp.trans_isBigO (g_div_isBigO_g hk1)
    have hdiff_O : (fun n : ℕ => E A' C' n - E A C (n / k)) =O[Filter.atTop] (fun _ : ℕ => 2 * C) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.Eventually.of_forall fun n => ?_⟩
      simp only [one_mul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * C)]
      exact hdiff_bound n
    have hdiff_o : (fun n : ℕ => E A' C' n - E A C (n / k)) =o[Filter.atTop] g :=
      hdiff_O.trans_isLittleO (const_isLittleO_g (2 * C))
    have hsum := hdiff_o.add hE_div
    refine hsum.congr_left (fun n => by ring)

private lemma sum_r23_eq_ncard {A : Set ℕ} (hA : A ⊆ Set.Ioi 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), r23 A m =
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 2 * p.1 + 3 * p.2 ≤ N}.ncard := by
  classical
  let U : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    (fun p => p.1 ∈ A ∧ p.2 ∈ A ∧ 2 * p.1 + 3 * p.2 ≤ N)
  have hU_coe : (U : Set (ℕ × ℕ)) = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 2 * p.1 + 3 * p.2 ≤ N} := by
    ext ⟨a, b⟩
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ha, hb, hle⟩; exact ⟨ha, hb, hle⟩
    · rintro ⟨ha, hb, hle⟩
      have ha1 : 1 ≤ a := hA ha
      have hb1 : 1 ≤ b := hA hb
      exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, ha, hb, hle⟩
  rw [← hU_coe, Set.ncard_coe_finset]
  have hfib : U.card = ∑ m ∈ Finset.range (N + 1),
      (U.filter (fun p => 2 * p.1 + 3 * p.2 = m)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => 2 * p.1 + 3 * p.2)
      (fun p hp => by
        have h := (Finset.mem_filter.mp hp).2.2.2
        exact Finset.mem_range.mpr (by dsimp only; omega))
  rw [hfib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ N := by
    rw [Finset.mem_range] at hm; omega
  unfold r23
  have hfm_coe : ((U.filter (fun p => 2 * p.1 + 3 * p.2 = m)) : Set (ℕ × ℕ)) =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 2 * p.1 + 3 * p.2 = m} := by
    ext ⟨a, b⟩
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, ha, hb, _⟩, heq⟩; exact ⟨ha, hb, heq⟩
    · rintro ⟨ha, hb, heq⟩
      have ha1 : 1 ≤ a := hA ha
      have hb1 : 1 ≤ b := hA hb
      exact ⟨⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, ha, hb, by omega⟩, heq⟩
  rw [← hfm_coe, Set.ncard_coe_finset]

private lemma counting_bounds {A : Set ℕ} {C : ℝ}
    (hA : A ⊆ Set.Ioi 0) (hC : 0 < C) (hE : E A C =o[Filter.atTop] g) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      C * (x : ℝ) ≤ (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ∧
      (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ≤ 10 * C * (x : ℝ) := by
  have hev := (Asymptotics.isLittleO_iff.mp hE) (show (0 : ℝ) < C / 2 by linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N1, hN1⟩ := hev
  refine ⟨max 3 N1, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxN : N1 ≤ x := le_trans (le_max_right _ _) hx
  have hR_bounds : ∀ N : ℕ, max 3 N1 ≤ N →
      (C / 2) * (N : ℝ) ≤ ∑ m ∈ Finset.range (N + 1), (r23 A m : ℝ) ∧
      ∑ m ∈ Finset.range (N + 1), (r23 A m : ℝ) ≤ 2 * C * (N : ℝ) := by
    intro N hN
    have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
    have hNN : N1 ≤ N := le_trans (le_max_right _ _) hN
    have hEn := hN1 N hNN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (g_pos (by omega))] at hEn
    have hgle := g_le_self hN3
    have habs : |E A C N| ≤ (C / 2) * (N : ℝ) :=
      le_trans hEn (mul_le_mul_of_nonneg_left hgle (by linarith))
    have hEN : E A C N = (∑ m ∈ Finset.range (N + 1), (r23 A m : ℝ)) - C * ((N : ℝ) + 1) := by
      unfold E
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    rw [abs_le, hEN] at habs
    constructor <;> nlinarith
  have hsq_eq : ({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard) ^ 2 =
      ({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A} ×ˢ {a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}).ncard := by
    rw [Set.ncard_prod, sq]
  have hfin_set : {a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.Finite :=
    (Set.finite_Icc 1 x).subset (fun a ha => ⟨ha.1, ha.2.1⟩)
  have hlow_nat : ∑ m ∈ Finset.range (2 * x + 1), r23 A m ≤
      ({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard) ^ 2 := by
    rw [sum_r23_eq_ncard hA (2 * x), hsq_eq]
    apply Set.ncard_le_ncard _ (hfin_set.prod hfin_set)
    rintro ⟨a, b⟩ ⟨ha, hb, hle⟩
    have ha1 : 1 ≤ a := hA ha
    have hb1 : 1 ≤ b := hA hb
    exact ⟨⟨ha1, by omega, ha⟩, ⟨hb1, by omega, hb⟩⟩
  have hhigh_nat : ({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard) ^ 2 ≤
      ∑ m ∈ Finset.range (5 * x + 1), r23 A m := by
    rw [sum_r23_eq_ncard hA (5 * x), hsq_eq]
    have hfin_p : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 2 * p.1 + 3 * p.2 ≤ 5 * x}.Finite :=
      ((Set.finite_Icc 1 (5 * x)).prod (Set.finite_Icc 1 (5 * x))).subset (by
        rintro ⟨a, b⟩ ⟨ha, hb, hle⟩
        have h1 : 1 ≤ a := hA ha
        have h2 : 1 ≤ b := hA hb
        exact ⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩)
    apply Set.ncard_le_ncard _ hfin_p
    rintro ⟨a, b⟩ ⟨⟨_, hax, ha⟩, ⟨_, hbx, hb⟩⟩
    exact ⟨ha, hb, by omega⟩
  have h2 := hR_bounds (2 * x) (by omega)
  have h5 := hR_bounds (5 * x) (by omega)
  constructor
  · have hcast : (∑ m ∈ Finset.range (2 * x + 1), (r23 A m : ℝ)) ≤
        (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlow_nat
    have h2x : ((2 * x : ℕ) : ℝ) = 2 * (x : ℝ) := by push_cast; ring
    rw [h2x] at h2
    linarith
  · have hcast : (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.range (5 * x + 1), (r23 A m : ℝ) := by exact_mod_cast hhigh_nat
    have h5x : ((5 * x : ℕ) : ℝ) = 5 * (x : ℝ) := by push_cast; ring
    rw [h5x] at h5
    linarith

private lemma r23_isLittleO_g {A : Set ℕ} {C : ℝ} (hE : E A C =o[Filter.atTop] g) :
    (fun n : ℕ => (r23 A n : ℝ)) =o[Filter.atTop] g := by
  have htend_pred : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + 1, fun n hn => by omega⟩
  have hE_pred : (fun n : ℕ => E A C (n - 1)) =o[Filter.atTop] g :=
    (hE.comp_tendsto htend_pred).trans_isBigO g_pred_isBigO_g
  have hcomb : (fun n : ℕ => (E A C n - E A C (n - 1)) + C) =o[Filter.atTop] g :=
    (hE.sub hE_pred).add (const_isLittleO_g C)
  refine hcomb.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsplit : n = (n - 1) + 1 := by omega
  have hEeq : E A C n = E A C (n - 1) + ((r23 A n : ℝ) - C) := by
    unfold E
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_succ, ← hsplit]
  rw [hEeq]
  ring

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_156813.main := by
  intro h1 h2
  rintro ⟨A, C, hA, _, hC, hE⟩
  obtain ⟨A', C', hA', hC'_pos, hC'_le, hE'⟩ := homothety_counterexample hA hC hE
  have hcnt := counting_bounds hA' hC'_pos hE'
  have hr23_o := r23_isLittleO_g hE'
  rcases Classical.em (∃ B : ℕ, ∀ n : ℕ, OMA.S_mo_156813.r23 A' n ≤ B) with hb | hub
  · exact h1 ⟨A', C', hA', hC'_pos, hC'_le, hcnt, hb, hE'⟩
  · push Not at hub
    exact h2 ⟨A', C', hA', hC'_pos, hC'_le, hcnt, hub, hr23_o, hE'⟩

end OMA.R_mo_156813_R1
