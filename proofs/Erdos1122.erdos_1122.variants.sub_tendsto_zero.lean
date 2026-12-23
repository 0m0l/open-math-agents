import FormalConjectures.ErdosProblems.«1122»

open Filter
open scoped BigOperators Topology

private lemma shift {f : ℕ → ℝ} (hd : Tendsto (fun n ↦ f (n + 1) - f n) atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun n ↦ f (n + r) - f n) atTop (𝓝 0) := by
  induction r with
  | zero => simpa using tendsto_const_nhds
  | succ r ih =>
    have h := (hd.comp (tendsto_add_atTop_nat r)).add ih
    simpa only [add_zero] using h.congr fun n ↦ by simp only [Function.comp_apply]; ring

private lemma add_all {f : ℕ → ℝ} (hf : ∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b)
    (hd : Tendsto (fun n ↦ f (n + 1) - f n) atTop (𝓝 0)) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    f (a * b) = f a + f b := by
  let n j := 1 + a * b * j
  let r := a * b + 1 - b
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hr : r + b = a * b + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le (Nat.le_mul_of_pos_left b ha))
  have hnear j : b * n j + r = 1 + a * (b * (b * j + 1)) := by
    dsimp only [n]; rw [show b * (1 + a * b * j) + r = (r + b) + b * (a * b * j) by ring, hr]; ring
  have habn j : f (a * b * n j) = f (a * b) + f (n j) := hf _ hab _ (by dsimp [n]; omega) (by simp [n])
  have hbn j : f (b * n j) = f b + f (n j) :=
    hf b hb _ (by dsimp [n]; omega) (by change b.Coprime (1 + a * b * j); rw [show a * b * j = b * (a * j) by ring]; simp)
  have han j : f (a * (b * n j + r)) = f a + f (b * n j + r) := by rw [hnear]; exact hf a ha _ (by omega) (by simp)
  have htop (m : ℕ) (hm : 0 < m) : Tendsto (fun j ↦ m * n j) atTop atTop :=
    tendsto_atTop_atTop.2 fun B ↦ ⟨B, fun j hj ↦ hj.trans (((Nat.le_mul_of_pos_left j hab).trans (by dsimp [n]; omega)).trans (Nat.le_mul_of_pos_left _ hm))⟩
  have h1 : Tendsto (fun j ↦ f (a * (b * n j + r)) - f (a * b * n j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.mul_add, Nat.mul_assoc] using (shift hd (a * r)).comp (htop (a * b) hab)
  have hc : Tendsto (fun _ : ℕ ↦ f a + f b - f (a * b)) atTop (𝓝 0) := by
    have h := h1.sub ((shift hd r).comp (htop b hb))
    rw [sub_self] at h
    exact h.congr fun j ↦ by simp only [Function.comp_apply, han, habn, hbn]; ring
  linarith [tendsto_nhds_unique tendsto_const_nhds hc]

private lemma binEst {f : ℕ → ℝ} (hf : ∀ {a b : ℕ}, 0 < a → 0 < b → f (a * b) = f a + f b)
    (hd : Tendsto (fun n ↦ f (n + 1) - f n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, |f n - f 2 * (Nat.log 2 n : ℝ)| ≤ C + ε * (Nat.log 2 n : ℝ) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hd ε hε)
  let C : ℝ := ∑ n ∈ Finset.range (T + 2), |f n - f 2 * (Nat.log 2 n : ℝ)|
  refine ⟨C, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < T + 2
    · exact (Finset.single_le_sum (f := fun m ↦ |f m - f 2 * (Nat.log 2 m : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 hn)).trans (le_add_of_nonneg_right (by positivity))
    · let q := n / 2
      have hq : 0 < q := by dsimp [q]; omega
      have herr : |f n - f (2 * q)| ≤ ε := by
        rcases (show n = 2 * q ∨ n = 2 * q + 1 by dsimp [q]; omega) with h | h
        · rw [h, sub_self, abs_zero]; exact hε.le
        · rw [h]; simpa [Real.dist_eq] using (hT (2 * q) (by omega)).le
      have hl : Nat.log 2 n = Nat.log 2 q + 1 := Nat.log_of_one_lt_of_le (by decide) (by omega)
      calc |f n - f 2 * (Nat.log 2 n : ℝ)|
          = |(f n - f (2 * q)) + (f q - f 2 * (Nat.log 2 q : ℝ))| := by
            rw [hl, Nat.cast_add, Nat.cast_one, hf (by decide) hq]; congr 1; ring
        _ ≤ |f n - f (2 * q)| + |f q - f 2 * (Nat.log 2 q : ℝ)| := abs_add_le _ _
        _ ≤ ε + (C + ε * (Nat.log 2 q : ℝ)) := add_le_add herr (ih q (Nat.div_lt_self (by omega) (by decide)))
        _ = C + ε * (Nat.log 2 n : ℝ) := by rw [hl, Nat.cast_add, Nat.cast_one]; ring

theorem OMA.solution : type_of% @Erdos1122.erdos_1122.variants.sub_tendsto_zero := by
  intro f hf hd
  have hadd := @add_all f hf hd
  have hf1 : f 1 = 0 := by have := hadd one_pos one_pos; rw [one_mul] at this; linarith
  refine ⟨f 2 / Real.log 2, fun m hm ↦ ?_⟩
  by_cases hm1 : m = 1
  · simp [hm1, hf1]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let α := Real.log (m : ℝ) / Real.log 2
  have hα : 0 < α := div_pos (Real.log_pos (by exact_mod_cast (show 1 < m by omega))) hl2
  rw [show f 2 / Real.log 2 * Real.log (m : ℝ) = f 2 * α by dsimp [α]; ring]
  by_contra hne
  let δ := |f m - f 2 * α|
  have hδ : 0 < δ := abs_pos.2 (sub_ne_zero.2 hne)
  let ε := (δ / 2) / α
  obtain ⟨C, hC⟩ := binEst hadd hd (ε := ε) (div_pos (by positivity) hα)
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + |f 2|) / (δ / 2))
  have hkl := (div_lt_iff₀ (by positivity : 0 < δ / 2)).1 hk
  let N := m ^ k
  have hN : 0 < N := pow_pos hm k
  have hpow (e : ℕ) : f (m ^ e) = (e : ℝ) * f m := by
    induction e with | zero => simp [hf1] | succ e ih => rw [pow_succ, hadd (pow_pos hm e) hm, ih, Nat.cast_succ]; ring
  have hlN : Real.log (N : ℝ) / Real.log 2 = (k : ℝ) * α := by dsimp [N, α]; rw [Nat.cast_pow, Real.log_pow]; ring
  have hlo : (Nat.log 2 N : ℝ) ≤ (k : ℝ) * α := by
    rw [← hlN, le_div_iff₀ hl2, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hN.ne')
  have hhi : (k : ℝ) * α < (Nat.log 2 N : ℝ) + 1 := by
    rw [← hlN, div_lt_iff₀ hl2]
    have hlt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) N
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using Real.log_lt_log (by exact_mod_cast hN) hlt
  have hsc : |f 2 * ((Nat.log 2 N : ℝ) - (k : ℝ) * α)| ≤ |f 2| := by
    have hgap : |(Nat.log 2 N : ℝ) - (k : ℝ) * α| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap (abs_nonneg (f 2))
  have hbd : (k : ℝ) * δ ≤ C + |f 2| + (k : ℝ) * (δ / 2) := by
    calc (k : ℝ) * δ = |(k : ℝ) * (f m - f 2 * α)| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      _ = |(f N - f 2 * (Nat.log 2 N : ℝ)) + f 2 * ((Nat.log 2 N : ℝ) - (k : ℝ) * α)| := by rw [hpow k]; congr 1; ring
      _ ≤ |f N - f 2 * (Nat.log 2 N : ℝ)| + |f 2 * ((Nat.log 2 N : ℝ) - (k : ℝ) * α)| := abs_add_le _ _
      _ ≤ (C + ε * (Nat.log 2 N : ℝ)) + |f 2| := add_le_add (hC N) hsc
      _ ≤ (C + ε * ((k : ℝ) * α)) + |f 2| := by have : 0 < ε := div_pos (by positivity) hα; gcongr
      _ = C + |f 2| + (k : ℝ) * (δ / 2) := by rw [show ε * ((k : ℝ) * α) = (k : ℝ) * (ε * α) by ring, div_mul_cancel₀ _ hα.ne']; ring
  nlinarith only [hbd, hkl]
