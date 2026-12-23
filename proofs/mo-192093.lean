import OMAStatements.S_mo_192093

open OMA.S_mo_192093

namespace OMA.P_mo_192093

open Filter Topology

noncomputable def tt (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

lemma tt_nonneg (j : ℕ) : 0 ≤ tt j := by unfold tt; positivity

lemma tt_le_one (j : ℕ) : tt j ≤ 1 := by
  unfold tt; exact pow_le_one₀ (by norm_num) (by norm_num)

noncomputable def mat (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if Even j then !![1, 0; tt j, 1 - tt j] else !![1 - tt j, tt j; 0, 1]

noncomputable def MM (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := mat (Nat.log 16 (n - 1))

lemma mat_trans (j : ℕ) : IsTransition (mat j) := by
  have h0 := tt_nonneg j
  have h1 := tt_le_one j
  unfold mat
  split_ifs
  · refine ⟨fun i k => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases k <;> simp <;> linarith
    · fin_cases i <;> simp [Fin.sum_univ_two]
  · refine ⟨fun i k => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases k <;> simp <;> linarith
    · fin_cases i <;> simp [Fin.sum_univ_two]

lemma prod_succ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    prodUpTo M (n + 1) = prodUpTo M n * M (n + 1) := by
  unfold prodUpTo
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

lemma rowinv (n : ℕ) : 0 ≤ prodUpTo MM n 0 0 ∧ 0 ≤ prodUpTo MM n 0 1 ∧
    prodUpTo MM n 0 0 + prodUpTo MM n 0 1 = 1 := by
  induction n with
  | zero => simp [prodUpTo]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    obtain ⟨hnn, hrow⟩ := mat_trans (Nat.log 16 n)
    have e : MM (n + 1) = mat (Nat.log 16 n) := by simp [MM]
    rw [prod_succ, e]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have r0 := hrow 0
    have r1 := hrow 1
    simp only [Fin.sum_univ_two] at r0 r1
    refine ⟨add_nonneg (mul_nonneg a (hnn 0 0)) (mul_nonneg b (hnn 1 0)),
      add_nonneg (mul_nonneg a (hnn 0 1)) (mul_nonneg b (hnn 1 1)), ?_⟩
    linear_combination (prodUpTo MM n 0 0) * r0 + (prodUpTo MM n 0 1) * r1 + c

lemma decay_even (j : ℕ) (hj : Even j) : ∀ m, m ≤ 15 * 16 ^ j →
    prodUpTo MM (16 ^ j + m) 0 1 ≤ (1 - tt j) ^ m := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [add_zero, pow_zero]
    linarith [(rowinv (16 ^ j)).1, (rowinv (16 ^ j)).2.2]
  | succ m ih =>
    intro hm
    have hp : 16 ^ (j + 1) = 16 * 16 ^ j := by ring
    have hlog : Nat.log 16 (16 ^ j + m) = j := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · omega
      · omega
    have e : MM (16 ^ j + m + 1) = mat j := by simp [MM, hlog]
    have key : prodUpTo MM (16 ^ j + m + 1) 0 1 = prodUpTo MM (16 ^ j + m) 0 1 * (1 - tt j) := by
      rw [prod_succ, e]
      simp [Matrix.mul_apply, Fin.sum_univ_two, mat, hj]
    rw [← add_assoc, key, pow_succ]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (by linarith [tt_le_one j])

lemma decay_odd (j : ℕ) (hj : ¬ Even j) : ∀ m, m ≤ 15 * 16 ^ j →
    prodUpTo MM (16 ^ j + m) 0 0 ≤ (1 - tt j) ^ m := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [add_zero, pow_zero]
    linarith [(rowinv (16 ^ j)).2.1, (rowinv (16 ^ j)).2.2]
  | succ m ih =>
    intro hm
    have hp : 16 ^ (j + 1) = 16 * 16 ^ j := by ring
    have hlog : Nat.log 16 (16 ^ j + m) = j := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · omega
      · omega
    have e : MM (16 ^ j + m + 1) = mat j := by simp [MM, hlog]
    have key : prodUpTo MM (16 ^ j + m + 1) 0 0 = prodUpTo MM (16 ^ j + m) 0 0 * (1 - tt j) := by
      rw [prod_succ, e]
      simp [Matrix.mul_apply, Fin.sum_univ_two, mat, hj]
    rw [← add_assoc, key, pow_succ]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (by linarith [tt_le_one j])

lemma bern (j : ℕ) (hj : 1 ≤ j) : (1 - tt j) ^ (16 ^ j) ≤ 1 / 9 := by
  have h0 := tt_nonneg j
  have h1 := tt_le_one j
  have hK : (9 : ℝ) ≤ (1 + tt j) ^ (16 ^ j) := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ tt j by linarith) (16 ^ j)
    have h8 : ((16 ^ j : ℕ) : ℝ) * tt j = 8 ^ j := by
      unfold tt; push_cast; rw [← mul_pow]; norm_num
    have h88 : (8 : ℝ) ≤ 8 ^ j := le_self_pow₀ (by norm_num) (by omega)
    linarith
  have hp : (1 - tt j) ^ (16 ^ j) * (1 + tt j) ^ (16 ^ j) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hnn : 0 ≤ (1 - tt j) ^ (16 ^ j) := pow_nonneg (by linarith) _
  nlinarith

lemma big_even (j : ℕ) (hj : Even j) (hj1 : 1 ≤ j) (n : ℕ) (h1 : 2 * 16 ^ j < n)
    (h2 : n ≤ 16 ^ (j + 1)) : 8 / 9 ≤ prodUpTo MM n 0 0 := by
  have hp : 16 ^ (j + 1) = 16 * 16 ^ j := by ring
  obtain ⟨m, rfl⟩ : ∃ m, n = 16 ^ j + m := ⟨n - 16 ^ j, by omega⟩
  have hd := decay_even j hj m (by omega)
  have hmono : (1 - tt j) ^ m ≤ (1 - tt j) ^ (16 ^ j) :=
    pow_le_pow_of_le_one (by linarith [tt_le_one j]) (by linarith [tt_nonneg j]) (by omega)
  have hb := bern j hj1
  linarith [(rowinv (16 ^ j + m)).2.2]

lemma small_odd (j : ℕ) (hj : ¬ Even j) (hj1 : 1 ≤ j) (n : ℕ) (h1 : 2 * 16 ^ j < n)
    (h2 : n ≤ 16 ^ (j + 1)) : prodUpTo MM n 0 0 ≤ 1 / 9 := by
  have hp : 16 ^ (j + 1) = 16 * 16 ^ j := by ring
  obtain ⟨m, rfl⟩ : ∃ m, n = 16 ^ j + m := ⟨n - 16 ^ j, by omega⟩
  have hd := decay_odd j hj m (by omega)
  have hmono : (1 - tt j) ^ m ≤ (1 - tt j) ^ (16 ^ j) :=
    pow_le_pow_of_le_one (by linarith [tt_le_one j]) (by linarith [tt_nonneg j]) (by omega)
  have hb := bern j hj1
  linarith

lemma ces (N : ℕ) :
    cesaro MM N 0 0 = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, prodUpTo MM n 0 0 := by
  simp [cesaro, Matrix.sum_apply]

lemma sumsplit (a N : ℕ) (h : 2 * a ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, prodUpTo MM n 0 0 =
      ∑ n ∈ Finset.Icc 1 (2 * a), prodUpTo MM n 0 0 +
        ∑ n ∈ Finset.Ioc (2 * a) N, prodUpTo MM n 0 0 := by
  rw [← Finset.sum_union]
  · congr 1
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · intro hh; omega
    · intro hh; omega
  · rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega

lemma ces_even (j : ℕ) (hj : Even j) (hj1 : 1 ≤ j) :
    7 / 9 ≤ cesaro MM (16 ^ (j + 1)) 0 0 := by
  have hp : 16 ^ (j + 1) = 16 * 16 ^ j := by ring
  have ha1 : 1 ≤ 16 ^ j := Nat.one_le_pow _ _ (by norm_num)
  rw [ces, sumsplit (16 ^ j) _ (by omega)]
  have s1 : 0 ≤ ∑ n ∈ Finset.Icc 1 (2 * 16 ^ j), prodUpTo MM n 0 0 :=
    Finset.sum_nonneg (fun n _ => (rowinv n).1)
  have s2 := Finset.card_nsmul_le_sum (Finset.Ioc (2 * 16 ^ j) (16 ^ (j + 1)))
    (fun n => prodUpTo MM n 0 0) (8 / 9)
    (fun n hn => by
      simp only [Finset.mem_Ioc] at hn
      exact big_even j hj hj1 n hn.1 hn.2)
  rw [Nat.card_Ioc, nsmul_eq_mul] at s2
  rw [hp] at s2 ⊢
  rw [show 16 * 16 ^ j - 2 * 16 ^ j = 14 * 16 ^ j by omega] at s2
  push_cast at s2 ⊢
  have hpos : (0 : ℝ) < 16 * 16 ^ j := by positivity
  rw [le_inv_mul_iff₀ hpos]
  linarith

lemma ces_odd (j : ℕ) (hj : ¬ Even j) (hj1 : 1 ≤ j) :
    cesaro MM (16 ^ (j + 1)) 0 0 ≤ 2 / 9 := by
  have hp : 16 ^ (j + 1) = 16 * 16 ^ j := by ring
  have ha1 : 1 ≤ 16 ^ j := Nat.one_le_pow _ _ (by norm_num)
  rw [ces, sumsplit (16 ^ j) _ (by omega)]
  have s1 := Finset.sum_le_card_nsmul (Finset.Icc 1 (2 * 16 ^ j))
    (fun n => prodUpTo MM n 0 0) 1
    (fun n _ => by linarith [(rowinv n).2.1, (rowinv n).2.2])
  have s2 := Finset.sum_le_card_nsmul (Finset.Ioc (2 * 16 ^ j) (16 ^ (j + 1)))
    (fun n => prodUpTo MM n 0 0) (1 / 9)
    (fun n hn => by
      simp only [Finset.mem_Ioc] at hn
      exact small_odd j hj hj1 n hn.1 hn.2)
  rw [Nat.card_Icc, nsmul_eq_mul] at s1
  rw [Nat.card_Ioc, nsmul_eq_mul] at s2
  rw [hp] at s2 ⊢
  rw [show 2 * 16 ^ j + 1 - 1 = 2 * 16 ^ j by omega] at s1
  rw [show 16 * 16 ^ j - 2 * 16 ^ j = 14 * 16 ^ j by omega] at s2
  push_cast at s1 s2 ⊢
  have hpos : (0 : ℝ) < 16 * 16 ^ j := by positivity
  rw [inv_mul_le_iff₀ hpos]
  linarith

end OMA.P_mo_192093

open OMA.P_mo_192093 Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_192093.main := by
  refine ⟨MM, fun n => mat_trans _, ?_, ?_⟩
  · have hJ : Tendsto (fun n : ℕ => Nat.log 16 (n - 1)) atTop atTop :=
      tendsto_atTop_atTop.2 fun K =>
        ⟨16 ^ K + 1, fun n hn => Nat.le_log_of_pow_le (by norm_num) (by omega)⟩
    have hT : Tendsto (fun n : ℕ => tt (Nat.log 16 (n - 1))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hJ
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_
    have hb1 : ∀ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i k - tt j ≤ mat j i k := by
      intro j
      have h0 := tt_nonneg j
      unfold mat
      split_ifs <;> fin_cases i <;> fin_cases k <;> simp <;> linarith
    have hb2 : ∀ j, mat j i k ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i k + tt j := by
      intro j
      have h0 := tt_nonneg j
      unfold mat
      split_ifs <;> fin_cases i <;> fin_cases k <;> simp <;> linarith
    have hl := (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℝ) i k)).sub hT
    have hu := (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℝ) i k)).add hT
    simp only [sub_zero, add_zero] at hl hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => hb1 _) (fun n => hb2 _)
  · rintro ⟨L, hL⟩
    have hf : Tendsto (fun N => cesaro MM N 0 0) atTop (𝓝 (L 0 0)) :=
      ((continuous_id.matrix_elem 0 0).tendsto L).comp hL
    have hE : Tendsto (fun k : ℕ => 16 ^ ((2 * k + 2) + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 16)).comp
        (tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩)
    have hO : Tendsto (fun k : ℕ => 16 ^ ((2 * k + 1) + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 16)).comp
        (tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩)
    have h1 : 7 / 9 ≤ L 0 0 :=
      ge_of_tendsto' (hf.comp hE) (fun k => ces_even _ ⟨k + 1, by ring⟩ (by omega))
    have h2 : L 0 0 ≤ 2 / 9 :=
      le_of_tendsto' (hf.comp hO) (fun k => ces_odd _ (by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩) (by omega))
    linarith
