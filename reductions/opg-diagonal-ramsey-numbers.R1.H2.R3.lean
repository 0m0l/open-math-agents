import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

/-!
# A product criterion for diagonal growth

Write S(n) for the log of the product of the first n diagonal numbers.
The first estimate only compares products at successive powers of two.
The second measures shortfalls in the comparison of a diagonal number
with the geometric mean of all the two-part products at its index.
It allows cancellation between splits and exceptional indices.

A discrete derivative identity turns the second estimate into control of
downward variation between the dyadic samples. Finally, two short windows
on either side of each index recover the individual growth rates.
-/

namespace OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R3

open Filter Topology Finset OMA.S_opg_diagonal_ramsey_numbers

private noncomputable def F (n : ℕ) : ℝ := Real.log (diagonalRamsey n : ℝ)
private noncomputable def S (n : ℕ) : ℝ := ∑ i ∈ range n, F (i + 1)
private noncomputable def A (n : ℕ) : ℝ := S n / ((n : ℝ) * (n + 1 : ℝ))

private lemma F_nonneg (n : ℕ) : 0 ≤ F n := by
  unfold F
  by_cases h : diagonalRamsey n = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

private lemma A_nonneg (n : ℕ) : 0 ≤ A n :=
  div_nonneg (sum_nonneg fun i _ => F_nonneg (i+1)) (by positivity)

private lemma samples (h :
  ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
    ∀ j : ℕ, A (2 ^ (j+1)) ≤ A (2 ^ j) + e j) :
    ∃ L : ℝ, Tendsto (fun j : ℕ => A (2 ^ j)) atTop (𝓝 L) := by
  obtain ⟨e, he, hs, hu⟩ := h
  let B (j : ℕ) := A (2 ^ j) - ∑ i ∈ range j, e i
  have ha : Antitone B := by
    apply antitone_nat_of_succ_le
    intro j
    unfold B
    rw [sum_range_succ]
    linarith [hu j]
  have hb : BddBelow (Set.range B) := by
    refine ⟨-(∑' i, e i), ?_⟩
    rintro _ ⟨j, rfl⟩
    unfold B
    linarith [A_nonneg (2 ^ j), hs.sum_le_tsum (range j) (fun i _ => he i)]
  refine ⟨(⨅ j, B j) + ∑' i, e i, ?_⟩
  simpa only [B, sub_add_cancel] using (tendsto_atTop_ciInf ha hb).add hs.hasSum.tendsto_sum_nat

private lemma drop_bound {N n : ℕ} (hp : 0 < N) (hn : N ≤ n) :
    (N : ℝ)^3 * (A n - A (n+1)) ≤ max 0 (2 * S n - (n : ℝ) * F (n+1)) := by
  rcases le_total (A n) (A (n+1)) with h | h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
      (le_max_left _ _)
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hp hn)
  have hs : S (n+1) = S n + F (n+1) := sum_range_succ _ _
  calc
    _ ≤ ((n : ℝ) * (n+1) * (n+2)) * (A n - A (n+1)) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
      rw [pow_succ, sq]
      exact mul_le_mul (mul_le_mul hn' (by linarith) (by positivity) hn0.le)
        (by linarith) (by positivity) (by positivity)
    _ = 2 * S n - (n : ℝ) * F (n+1) := by
      unfold A
      rw [hs, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    _ ≤ _ := le_max_right _ _

private lemma block {N a b : ℕ} {ε : ℝ} (hp : 0 < N) (ha : N ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2*N)
    (he : ∑ n ∈ Ico N (2*N), max 0 (2 * S n - (n : ℝ) * F (n+1)) ≤ ε * (N : ℝ)^3) :
    A a - A b ≤ ε := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N : ℝ)^3)
  calc
    _ = ∑ n ∈ Ico a b, (N : ℝ)^3 * (A n - A (n+1)) := by
      rw [← mul_sum, sum_sub_distrib]
      have ht := sum_Ico_sub A hab
      rw [sum_sub_distrib] at ht
      rw [← neg_sub (A b), ← ht, neg_sub]
    _ ≤ ∑ n ∈ Ico a b, max 0 (2 * S n - (n : ℝ) * F (n+1)) :=
      sum_le_sum fun _ hn => drop_bound hp (ha.trans (mem_Ico.mp hn).1)
    _ ≤ ∑ n ∈ Ico N (2*N), max 0 (2 * S n - (n : ℝ) * F (n+1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_Ico.mpr ⟨ha.trans (mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans_le hb⟩
      · exact fun _ _ _ => le_max_left _ _
    _ ≤ _ := by rwa [mul_comm ((N : ℝ)^3) ε]

private lemma means (h₁ :
  ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
    ∀ j : ℕ, A (2 ^ (j+1)) ≤ A (2 ^ j) + e j)
    (h₂ :
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    let N : ℕ := 2 ^ j
    ∑ n ∈ Ico N (2*N), max 0 (2 * S n - (n : ℝ) * F (n+1)) ≤ ε * (N : ℝ)^3) : ∃ L : ℝ, Tendsto A atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := samples h₁
  refine ⟨L, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((h₂ (ε/2) (by positivity)).and (Metric.tendsto_nhds.mp hL (ε/2) (by positivity)))
  refine ⟨2^J, fun n hn => ?_⟩
  let j := Nat.log 2 n
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have ha : 2^j ≤ n := Nat.pow_log_le_self 2 hn0.ne'
  have hb : n ≤ 2 * 2^j := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  obtain ⟨he, hl⟩ := hJ j hj
  have hu := (hJ (j+1) (by omega)).2
  change dist (A (2^j)) L < _ at hl
  change dist (A (2^(j+1))) L < _ at hu
  rw [pow_succ'] at hu
  rw [Real.dist_eq, abs_lt] at hl hu ⊢
  have hleft := block (by positivity) le_rfl ha hb he
  have hright := block (by positivity) ha hb le_rfl he
  constructor <;> linarith

private noncomputable def scale (a : ℝ) (n : ℕ) : ℕ := ⌊a * n⌋₊

private lemma scaled {a : ℝ} (ha : 0 < a) :
    Tendsto (scale a) atTop atTop ∧
    Tendsto (fun n : ℕ => (scale a n : ℝ) / n) atTop (𝓝 a) := by
  refine ⟨tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha), ?_⟩
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop.congr (by simp)
  have hl := (tendsto_const_nhds (x := a)).sub ht
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    dsimp only [scale]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr (Nat.floor_le (by positivity))

private lemma sum_limit {L a : ℝ} (hL : Tendsto A atTop (𝓝 L)) {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop)
    (hr : Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => S (g n) / (n : ℝ)^2) atTop (𝓝 (L * a * a)) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop.congr (by simp)
  have h := ((hL.comp hg).mul hr).mul (hr.add ht)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hn hn'
  dsimp only [Function.comp_apply, A]
  field_simp

private lemma slope {L a : ℝ} (hL : Tendsto A atTop (𝓝 L)) (ha : 0 < a) (hne : a ≠ 1) :
    Tendsto (fun n : ℕ => (S (scale a n) - S n) / ((scale a n : ℝ) - n) / n)
      atTop (𝓝 (L * (a+1))) := by
  obtain ⟨hg, hr⟩ := scaled ha
  have hi : Tendsto (fun n : ℕ => ((id n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by positivity : (n : ℝ) ≠ 0)).symm
  have h := ((sum_limit hL hg hr).sub (sum_limit hL tendsto_id hi)).div
    (hr.sub (tendsto_const_nhds (x := 1))) (sub_ne_zero.mpr hne)
  rw [show (L * a * a - L * 1 * 1) / (a - 1) = L * (a+1) from
    (div_eq_iff (sub_ne_zero.mpr hne)).mpr (by ring)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, id_eq]
  rw [← sub_div, div_sub_one (by positivity : (n : ℝ) ≠ 0)]
  by_cases he : (scale a n : ℝ) = n
  · simp [he]
  field_simp [sub_ne_zero.mpr he]

private lemma interval (hm : ∀ i j, 0 < i → i ≤ j → F i ≤ F j)
    {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    F a ≤ (S b - S a) / ((b : ℝ) - a) ∧ (S b - S a) / ((b : ℝ) - a) ≤ F b := by
  have hp : (0 : ℝ) < b - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
  rw [le_div_iff₀ hp, div_le_iff₀ hp, mul_comm (F a), mul_comm (F b)]
  unfold S
  rw [← sum_Ico_eq_sub _ hab.le]
  have hc (y : ℝ) : ((b : ℝ) - a) * y = ∑ _i ∈ Ico a b, y := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab.le]
  rw [hc, hc]
  constructor
  · exact sum_le_sum fun i hi => hm a (i+1) ha (Nat.le_succ_of_le (mem_Ico.mp hi).1)
  · exact sum_le_sum fun i hi => hm (i+1) b (Nat.succ_pos _) (mem_Ico.mp hi).2

private lemma density (hm : ∀ i j, 0 < i → i ≤ j → F i ≤ F j)
    {L : ℝ} (hL : Tendsto A atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 (2*L)) := by
  have hl : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall A_nonneg)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (show 0 < min 1 (ε / (L+1)) by positivity)
  obtain ⟨hd, hd'⟩ := lt_min_iff.mp hδ'
  have hsmall : δ * (L+1) < ε := (lt_div_iff₀ (by positivity)).mp hd'
  have h₁ : 0 < 1 - δ := by linarith
  have h₂ : 0 < 1 + δ := by positivity
  have lo := (slope hL h₁ (by linarith)).eventually
    (lt_mem_nhds (show 2*L - ε < L * (1-δ+1) by linarith))
  have hi := (slope hL h₂ (by linarith)).eventually
    (gt_mem_nhds (show L * (1+δ+1) < 2*L + ε by linarith))
  have small := (scaled h₁).2.eventually (gt_mem_nhds (show 1 - δ < 1 by linarith))
  have large := (scaled h₂).2.eventually (lt_mem_nhds (show 1 < 1 + δ by linarith))
  filter_upwards [lo, hi, small, large, (scaled h₁).1.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hlo hhi hs hg hp hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs' : scale (1-δ) n < n := by
    exact_mod_cast (div_lt_one hn').mp hs
  have hg' : n < scale (1+δ) n := by
    exact_mod_cast (one_lt_div hn').mp hg
  have hlow := (interval hm hp hs').2
  have hupp := (interval hm hn hg').1
  rw [← neg_sub (S n), ← neg_sub (n : ℝ), neg_div_neg_eq] at hlo
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hlo.trans_le (div_le_div_of_nonneg_right hlow hn'.le)]
  · linarith [(div_le_div_of_nonneg_right hupp hn'.le).trans_lt hhi]

private lemma ramsey_order {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : diagonalRamsey b ≠ 0) :
    diagonalRamsey a ≠ 0 ∧ diagonalRamsey a ≤ diagonalRamsey b := by
  unfold diagonalRamsey at hb ⊢
  have hs := Set.nonempty_iff_ne_empty.mpr (mt (fun he => Or.inr he) (mt Nat.sInf_eq_zero.mpr hb))
  have hcopy : (⊤ : SimpleGraph (Fin a)).IsContained (⊤ : SimpleGraph (Fin b)) :=
    (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hab)).isContained
  constructor
  · intro hz
    rcases Nat.sInf_eq_zero.mp hz with hf | he
    · rcases hf (⊥ : SimpleGraph (Fin 0)) with hc | hc <;>
        obtain ⟨f⟩ := hc <;> exact Fin.elim0 (f ⟨0, ha⟩)
    · obtain ⟨c, hc⟩ := hs
      exact Set.eq_empty_iff_forall_notMem.mp he c
        (fun G => (hc G).imp hcopy.trans hcopy.trans)
  · exact Nat.sInf_le (fun G => (Nat.sInf_mem hs G).imp hcopy.trans hcopy.trans)

/-- Summable excess in the upper product estimate at powers of two. -/
def H1 : Prop :=
  let f (n : ℕ) := Real.log (diagonalRamsey n : ℝ)
  let s (n : ℕ) := ∑ i ∈ range n, f (i+1)
  let avg (n : ℕ) := s n / ((n : ℝ) * (n+1 : ℝ))
  ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
    ∀ j : ℕ, avg (2 ^ (j+1)) ≤ avg (2 ^ j) + e j

/-- Sum the positive log deficits over one block, after pooling all splits
of each index n+1 into i and n+1-i. The budget is subcubic. -/
def H2 : Prop :=
  let f (n : ℕ) := Real.log (diagonalRamsey n : ℝ)
  let s (n : ℕ) := ∑ i ∈ range n, f (i+1)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    let N : ℕ := 2 ^ j
    ∑ n ∈ Ico N (2*N), max 0 (2 * s n - (n : ℝ) * f (n+1)) ≤ ε * (N : ℝ)^3

theorem main : H1 → H2 → OMA.R_opg_diagonal_ramsey_numbers_R1.H2 := by
  intro h₁ h₂ m
  have hp : 0 < 1 / ((m : ℝ) + 1) := by positivity
  by_cases h : ∀ n : ℕ, 0 < n → diagonalRamsey n ≠ 0
  · have hm : ∀ i j, 0 < i → i ≤ j → F i ≤ F j := by
      intro i j hi hij
      have hle := (ramsey_order hi hij (h j (hi.trans_le hij))).2
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (h i hi))
        (by exact_mod_cast hle)
    obtain ⟨L, hL⟩ := means h₁ h₂
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (density hm hL)
      ((1 / ((m : ℝ) + 1))/2) (by positivity)
    refine ⟨N, fun i j hi hj => ?_⟩
    have hdist := dist_triangle_right (F i / i) (F j / j) (2*L)
    rw [← Real.dist_eq]
    exact hdist.trans (by linarith [hN i hi, hN j hj])
  · push Not at h
    obtain ⟨n, hn, hz⟩ := h
    have tail (k : ℕ) (hk : n ≤ k) : diagonalRamsey k = 0 := by
      by_contra hne
      exact (ramsey_order hn hk hne).1 hz
    refine ⟨n, fun i j hi hj => ?_⟩
    simpa only [tail i hi, tail j hj, Nat.cast_zero, Real.log_zero, zero_div,
      sub_zero, abs_zero] using hp.le

end OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R3
