import OMAReductions.R_oeis_a225130_R1

namespace H2Proof


open PowerSeries

section NeumannL1

lemma summable_norm_coeff_mul {f g : PowerSeries ℝ}
    (hf : Summable (fun n => ‖coeff n f‖))
    (hg : Summable (fun n => ‖coeff n g‖)) :
    Summable (fun n => ‖coeff n (f * g)‖) ∧
      ∑' n, ‖coeff n (f * g)‖ ≤ (∑' n, ‖coeff n f‖) * (∑' n, ‖coeff n g‖) := by
  have hprod : Summable (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff p.1 f‖ * ‖coeff p.2 g‖) := by
    exact summable_sum_mul_antidiagonal_of_summable_norm' (f := fun n => ‖coeff n f‖)
      (g := fun n => ‖coeff n g‖) (by simpa using hf) hf (by simpa using hg) hg
  have hle : ∀ n : ℕ, ‖coeff n (f * g)‖ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff p.1 f‖ * ‖coeff p.2 g‖ := by
    intro n
    rw [coeff_mul]
    calc ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 f * coeff p.2 g‖
        ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff p.1 f * coeff p.2 g‖ := norm_sum_le _ _
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff p.1 f‖ * ‖coeff p.2 g‖ := by
          simp_rw [norm_mul]
  have hsum : Summable (fun n => ‖coeff n (f * g)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hprod
  refine ⟨hsum, ?_⟩
  calc ∑' n, ‖coeff n (f * g)‖
      ≤ ∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff p.1 f‖ * ‖coeff p.2 g‖ :=
        hsum.tsum_le_tsum hle hprod
    _ = (∑' n, ‖coeff n f‖) * (∑' n, ‖coeff n g‖) := by
        rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          (by simpa using hf) (by simpa using hg)]

lemma summable_norm_coeff_pow {E : PowerSeries ℝ}
    (hE : Summable (fun n => ‖coeff n E‖)) (k : ℕ) :
    Summable (fun n => ‖coeff n (E ^ k)‖) ∧
      ∑' n, ‖coeff n (E ^ k)‖ ≤ (∑' n, ‖coeff n E‖) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    have h1 : (fun n => ‖coeff n (1 : PowerSeries ℝ)‖) = fun n => if n = 0 then (1 : ℝ) else 0 := by
      ext n; by_cases h : n = 0 <;> simp [coeff_one, h]
    rw [h1]
    exact ⟨summable_of_ne_finset_zero (s := {0}) (by simp), by simp⟩
  | succ k ih =>
    rw [pow_succ']
    obtain ⟨hs, hle⟩ := summable_norm_coeff_mul hE ih.1
    refine ⟨hs, ?_⟩
    calc ∑' n, ‖coeff n (E * E ^ k)‖
        ≤ (∑' n, ‖coeff n E‖) * (∑' n, ‖coeff n (E ^ k)‖) := hle
      _ ≤ (∑' n, ‖coeff n E‖) * (∑' n, ‖coeff n E‖) ^ k :=
          mul_le_mul_of_nonneg_left ih.2 (tsum_nonneg (fun _ => norm_nonneg _))
      _ = (∑' n, ‖coeff n E‖) ^ (k + 1) := by rw [pow_succ']

theorem exists_l1_inv_of_approx {D A : PowerSeries ℝ}
    (hD : Summable (fun n => ‖coeff n D‖))
    (hA : Summable (fun n => ‖coeff n A‖))
    (hE_lt : ∑' n, ‖coeff n (1 - D * A)‖ < 1) :
    ∃ U : PowerSeries ℝ, D * U = 1 ∧ Summable (fun n => ‖coeff n U‖) := by
  set E : PowerSeries ℝ := 1 - D * A
  have h1 : Summable (fun n => ‖coeff n (1 : PowerSeries ℝ)‖) := by
    have := (summable_norm_coeff_pow hD 0).1
    simpa using this
  have hDA : Summable (fun n => ‖coeff n (D * A)‖) := (summable_norm_coeff_mul hD hA).1
  have hE : Summable (fun n => ‖coeff n E‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (h1.add hDA)
    change ‖coeff n (1 - D * A)‖ ≤ ‖coeff n (1 : PowerSeries ℝ)‖ + ‖coeff n (D * A)‖
    rw [map_sub]
    exact norm_sub_le _ _
  set r : ℝ := ∑' n, ‖coeff n E‖
  have hr0 : 0 ≤ r := tsum_nonneg (fun _ => norm_nonneg _)
  have hr1 : r < 1 := hE_lt
  have hpow : ∀ k, Summable (fun n => ‖coeff n (E ^ k)‖) ∧ ∑' n, ‖coeff n (E ^ k)‖ ≤ r ^ k :=
    summable_norm_coeff_pow hE
  -- Define V = ∑_{k=0}^∞ E^k coefficientwise
  have hcoeff_le : ∀ n k, ‖coeff n (E ^ k)‖ ≤ r ^ k := fun n k =>
    le_trans (Summable.le_tsum (hpow k).1 n (fun _ _ => norm_nonneg _)) (hpow k).2
  have hsum_k : ∀ n, Summable (fun k => ‖coeff n (E ^ k)‖) := fun n =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hcoeff_le n) (summable_geometric_of_lt_one hr0 hr1)
  let V : PowerSeries ℝ := PowerSeries.mk (fun n => ∑' k, coeff n (E ^ k))
  -- Show Summable (fun n => ‖coeff n V‖)
  have hV : Summable (fun n => ‖coeff n V‖) := by
    have hpair' : Summable (fun p : ℕ × ℕ => ‖coeff p.2 (E ^ p.1)‖) := by
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      refine ⟨fun k => (hpow k).1, ?_⟩
      exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
        (fun k => (hpow k).2) (summable_geometric_of_lt_one hr0 hr1)
    have hswap : Summable (fun n => ∑' k, ‖coeff n (E ^ k)‖) := by
      have hcomm : Summable (fun p : ℕ × ℕ => ‖coeff p.1 (E ^ p.2)‖) :=
        (Equiv.prodComm ℕ ℕ).summable_iff.mp hpair'
      exact ((summable_prod_of_nonneg (fun _ : ℕ × ℕ => norm_nonneg _)).mp hcomm).2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hswap
    simp only [V, coeff_mk]
    exact norm_tsum_le_tsum_norm (hsum_k n)
  -- Show (1 - E) * V = 1
  have hEV : (1 - E) * V = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_mul]
    have hstep : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 E * coeff p.2 V =
        ∑' k, coeff n (E ^ (k + 1)) := by
      simp only [V, coeff_mk]
      have hmul : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          coeff p.1 E * ∑' k, coeff p.2 (E ^ k) = ∑' k, coeff p.1 E * coeff p.2 (E ^ k) :=
        fun p _ => (tsum_mul_left).symm
      rw [Finset.sum_congr rfl hmul]
      have hswap_sum := Summable.tsum_finsetSum (s := Finset.HasAntidiagonal.antidiagonal n)
        (f := fun p k => coeff p.1 E * coeff p.2 (E ^ k))
        (fun p _ => ((hsum_k p.2).of_norm).mul_left (coeff p.1 E))
      rw [← hswap_sum]
      refine tsum_congr (fun k => ?_)
      rw [pow_succ', coeff_mul]
    rw [hstep]
    simp only [V, coeff_mk]
    have hsplit := ((hsum_k n).of_norm).tsum_eq_zero_add
    rw [pow_zero] at hsplit
    exact sub_eq_of_eq_add hsplit
  refine ⟨A * V, ?_, (summable_norm_coeff_mul hA hV).1⟩
  calc D * (A * V) = (D * A) * V := (mul_assoc D A V).symm
    _ = (1 - E) * V := by simp [E]
    _ = 1 := hEV

end NeumannL1


open Finset Real ArithmeticFunction

section Prime5Bound

def chi (n : ℕ) : ℝ :=
  if n % 6 = 1 then 1 else if n % 6 = 5 then -1 else 0

lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  unfold chi
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt a (by norm_num : 0 < 6)
  have hb := Nat.mod_lt b (by norm_num : 0 < 6)
  interval_cases (a % 6) <;> interval_cases (b % 6) <;> norm_num

lemma abs_chi_le_one (n : ℕ) : |chi n| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

/-- Alternating sum of an antitone nonneg sequence is between `0` and `u 0`. -/
lemma alt_sum_bounds {u : ℕ → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_anti : Antitone u) (n : ℕ) :
    0 ≤ ∑ i ∈ range n, (-1 : ℝ) ^ i * u i ∧ ∑ i ∈ range n, (-1 : ℝ) ^ i * u i ≤ u 0 := by
  have heven : ∀ k, 0 ≤ ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * u i := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, sum_range_succ, sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, h1]; norm_num
      rw [h1, h2]
      have := hu_anti (show 2 * k ≤ 2 * k + 1 by omega)
      linarith
  have hodd : ∀ k, ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * u i ≤ u 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, sum_range_succ, sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
      rw [h1, h2]
      have := hu_anti (show 2 * k + 1 ≤ 2 * k + 1 + 1 by omega)
      linarith
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    refine ⟨heven k, ?_⟩
    have h1 : ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * u i =
        (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * u i) + u (2 * k) := by
      rw [sum_range_succ, pow_mul]; norm_num
    have := hodd k
    have := hu_nn (2 * k)
    linarith
  · refine ⟨?_, hodd k⟩
    have h1 : ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * u i =
        (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * u i) + u (2 * k) := by
      rw [sum_range_succ, pow_mul]; norm_num
    have := heven k
    have := hu_nn (2 * k)
    linarith

/-- The `i`-th integer coprime to 6: `1, 5, 7, 11, 13, ...`. -/
def coprime6 (i : ℕ) : ℕ := 3 * i + 1 + i % 2

lemma coprime6_strictMono : StrictMono coprime6 := by
  intro a b hab; unfold coprime6; omega

lemma chi_coprime6 (i : ℕ) : chi (coprime6 i) = (-1 : ℝ) ^ i := by
  unfold chi coprime6
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (3 * (k + k) + 1 + (k + k) % 2) % 6 = 1 := by omega
    rw [hmod]; simp [← two_mul, pow_mul]
  · have hmod : (3 * (2 * k + 1) + 1 + (2 * k + 1) % 2) % 6 = 5 := by omega
    rw [hmod]; simp [pow_succ, pow_mul]

/-- Any `∑ m ∈ Icc a b, chi m * f m` for nonneg antitone `f` on `[a, b]` has `|sum| ≤ f a`. -/
lemma abs_sum_chi_mul_le {f : ℕ → ℝ} {a b : ℕ}
    (hf_nn : ∀ m, a ≤ m → 0 ≤ f m)
    (hf_anti : ∀ m₁ m₂, a ≤ m₁ → m₁ ≤ m₂ → f m₂ ≤ f m₁) :
    |∑ m ∈ Icc a b, chi m * f m| ≤ f a := by
  let S := (range (b + 1)).filter (fun i => a ≤ coprime6 i ∧ coprime6 i ≤ b)
  have hsum_eq : ∑ m ∈ Icc a b, chi m * f m = ∑ i ∈ S, (-1 : ℝ) ^ i * f (coprime6 i) := by
    rw [← sum_filter_of_ne (p := fun m => m % 6 = 1 ∨ m % 6 = 5)]
    · symm
      refine sum_nbij' coprime6 (fun m => (m - 1) / 3) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [S, mem_filter, mem_range, mem_Icc] at hi ⊢
        refine ⟨hi.2, ?_⟩
        unfold coprime6; omega
      · intro m hm
        simp only [S, mem_filter, mem_range, mem_Icc] at hm ⊢
        unfold coprime6; omega
      · intro i _
        unfold coprime6; omega
      · intro m hm
        simp only [mem_filter, mem_Icc] at hm
        unfold coprime6; omega
      · intro i _
        rw [chi_coprime6]
    · intro m _ hm
      by_contra h
      push Not at h
      simp [chi, h.1, h.2] at hm
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · let i₀ := S.min' hS
    let i₁ := S.max' hS
    have hS_eq : S = Icc i₀ i₁ := by
      ext i
      simp only [mem_Icc]
      constructor
      · intro hi; exact ⟨min'_le S i hi, le_max' S i hi⟩
      · rintro ⟨h1, h2⟩
        have hi₀ := min'_mem S hS
        have hi₁ := max'_mem S hS
        simp only [S, mem_filter, mem_range] at hi₀ hi₁ ⊢
        have hc1 := coprime6_strictMono.monotone h1
        have hc2 := coprime6_strictMono.monotone h2
        refine ⟨Nat.lt_of_le_of_lt h2 hi₁.1, le_trans hi₀.2.1 hc1, le_trans hc2 hi₁.2.2⟩
    rw [hS_eq]
    have hshift : ∑ i ∈ Icc i₀ i₁, (-1 : ℝ) ^ i * f (coprime6 i) =
        (-1 : ℝ) ^ i₀ * ∑ j ∈ range (i₁ + 1 - i₀), (-1 : ℝ) ^ j * f (coprime6 (i₀ + j)) := by
      rw [mul_sum]
      symm
      refine sum_nbij' (fun j => i₀ + j) (fun i => i - i₀) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
      · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
      · intro j _; omega
      · intro i hi; simp only [mem_Icc] at hi; omega
      · intro j _; rw [pow_add]; ring
    rw [hshift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hi₀_mem := min'_mem S hS
    simp only [S, mem_filter, mem_range] at hi₀_mem
    have hbounds := alt_sum_bounds (u := fun j => f (coprime6 (i₀ + j)))
      (fun j => hf_nn _ (le_trans hi₀_mem.2.1 (coprime6_strictMono.monotone (Nat.le_add_right i₀ j))))
      (fun j₁ j₂ hj => hf_anti _ _
        (le_trans hi₀_mem.2.1 (coprime6_strictMono.monotone (Nat.le_add_right i₀ j₁)))
        (coprime6_strictMono.monotone (Nat.add_le_add_left hj i₀)))
      (i₁ + 1 - i₀)
    rw [abs_of_nonneg hbounds.1]
    exact le_trans hbounds.2 (hf_anti a (coprime6 (i₀ + 0)) le_rfl (by simpa using hi₀_mem.2.1))
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty, abs_zero]
    exact hf_nn a le_rfl

/-- `S_chi M = ∑ m ∈ Icc 1 M, chi m / m`. -/
noncomputable def S_chi (M : ℕ) : ℝ := ∑ m ∈ Icc 1 M, chi m / (m : ℝ)

lemma S_chi_ge (M : ℕ) (hM : 1 ≤ M) : (1 / 2 : ℝ) ≤ S_chi M := by
  by_cases hM5 : M < 5
  · interval_cases M
    · have : Icc 1 1 = {1} := by decide
      rw [S_chi, this]; simp [chi]; norm_num
    · have : Icc 1 2 = {1, 2} := by decide
      rw [S_chi, this]; simp [chi]; norm_num
    · have : Icc 1 3 = {1, 2, 3} := by decide
      rw [S_chi, this]; simp [chi]; norm_num
    · have : Icc 1 4 = {1, 2, 3, 4} := by decide
      rw [S_chi, this]; simp [chi]; norm_num
  · have hsplit : S_chi M = S_chi 5 + ∑ m ∈ Icc 6 M, chi m / (m : ℝ) := by
      unfold S_chi
      have h1 : Icc 1 M = Icc 1 5 ∪ Icc 6 M := by ext x; simp only [mem_union, mem_Icc]; omega
      rw [h1, sum_union (by rw [disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega)]
    rw [hsplit]
    have hS5 : S_chi 5 = 4 / 5 := by
      have : Icc 1 5 = {1, 2, 3, 4, 5} := by decide
      rw [S_chi, this]; simp [chi]; norm_num
    have htail : |∑ m ∈ Icc 6 M, chi m / (m : ℝ)| ≤ 1 / 6 := by
      have := abs_sum_chi_mul_le (f := fun m => (1 : ℝ) / m) (a := 6) (b := M)
        (fun m _ => by positivity)
        (fun m₁ m₂ hm₁ hm₁₂ => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm₁₂))
      simpa [div_eq_mul_inv] using this
    linarith [abs_le.mp htail]

lemma abs_S_chi_sub_le {M₁ M₂ : ℕ} (h1 : 1 ≤ M₁) (h12 : M₁ ≤ M₂) :
    |S_chi M₂ - S_chi M₁| ≤ 1 / (M₁ : ℝ) := by
  have hsplit : S_chi M₂ - S_chi M₁ = ∑ m ∈ Icc (M₁ + 1) M₂, chi m / (m : ℝ) := by
    unfold S_chi
    have h1' : Icc 1 M₂ = Icc 1 M₁ ∪ Icc (M₁ + 1) M₂ := by
      ext x; simp only [mem_union, mem_Icc]; omega
    rw [h1', sum_union (by rw [disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega)]
    ring
  rw [hsplit]
  have htail := abs_sum_chi_mul_le (f := fun m => (1 : ℝ) / m) (a := M₁ + 1) (b := M₂)
    (fun m _ => by positivity)
    (fun m₁ m₂ hm₁ hm₁₂ => one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m₁ by omega)) (by exact_mod_cast hm₁₂))
  have hle : (1 : ℝ) / ((M₁ + 1 : ℕ) : ℝ) ≤ 1 / (M₁ : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ M₁)
  calc |∑ m ∈ Icc (M₁ + 1) M₂, chi m / (m : ℝ)|
      = |∑ m ∈ Icc (M₁ + 1) M₂, chi m * ((1 : ℝ) / m)| := by simp [div_eq_mul_inv]
    _ ≤ 1 / ((M₁ + 1 : ℕ) : ℝ) := htail
    _ ≤ 1 / (M₁ : ℝ) := hle

lemma log_div_anti {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) : Real.log y / y ≤ Real.log x / x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [div_le_div_iff₀ hy0 hx0]
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith))
  have h1 : x * (Real.log y - Real.log x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left hlog hx0.le
    field_simp at this
    linarith
  nlinarith

/-- `T_chi N = ∑ n ∈ Icc 1 N, chi n * log n / n`. -/
noncomputable def T_chi (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, chi n * Real.log n / (n : ℝ)

lemma abs_T_chi_le (N : ℕ) : |T_chi N| ≤ 1 := by
  by_cases hN5 : N < 5
  · interval_cases N
    · simp [T_chi]
    · simp [T_chi, chi]
    · have : Icc 1 2 = {1, 2} := by decide
      rw [T_chi, this]; simp [chi]
    · have : Icc 1 3 = {1, 2, 3} := by decide
      rw [T_chi, this]; simp [chi]
    · have : Icc 1 4 = {1, 2, 3, 4} := by decide
      rw [T_chi, this]; simp [chi]
  · have hsplit : T_chi N = ∑ n ∈ Icc 5 N, chi n * (Real.log n / (n : ℝ)) := by
      unfold T_chi
      have h1 : Icc 1 N = Icc 1 4 ∪ Icc 5 N := by ext x; simp only [mem_union, mem_Icc]; omega
      rw [h1, sum_union (by rw [disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega)]
      have h14 : ∑ n ∈ Icc 1 4, chi n * Real.log n / (n : ℝ) = 0 := by
        have : Icc 1 4 = {1, 2, 3, 4} := by decide
        rw [this]; simp [chi]
      rw [h14, zero_add]
      refine sum_congr rfl (fun n _ => by ring)
    rw [hsplit]
    have htail := abs_sum_chi_mul_le (f := fun m => Real.log m / (m : ℝ)) (a := 5) (b := N)
      (fun m hm => div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))) (by positivity))
      (fun m₁ m₂ hm₁ hm₁₂ => log_div_anti (by exact_mod_cast (show 3 ≤ m₁ by omega)) (by exact_mod_cast hm₁₂))
    have h5 : Real.log (5 : ℕ) / ((5 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by norm_num)]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
      push_cast; linarith
    exact le_trans htail h5

/-- `T_chi N = ∑ d ∈ Icc 1 N, (chi d * Λ d / d) * S_chi (N / d)`. -/
lemma T_chi_eq_sum_vonMangoldt (N : ℕ) :
    T_chi N = ∑ d ∈ Icc 1 N, (chi d * Λ d / (d : ℝ)) * S_chi (N / d) := by
  unfold T_chi S_chi
  have hlog : ∀ n ∈ Icc 1 N, chi n * Real.log n / (n : ℝ) =
      ∑ d ∈ n.divisors, chi n * Λ d / (n : ℝ) := by
    intro n _
    rw [← vonMangoldt_sum (n := n), mul_sum, sum_div]
  rw [sum_congr rfl hlog]
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun q => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos h.2.1 (by omega)
    have hnd : d ≤ n := Nat.le_of_dvd (by omega) h.2.1
    refine ⟨⟨hd0, le_trans hnd h.1.2⟩, ⟨Nat.div_pos hnd hd0, Nat.div_le_div_right h.1.2⟩⟩
  · rintro ⟨d, m⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
    have hdm : d * m ≤ N := by
      calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d h.2.2
        _ ≤ N := Nat.mul_div_le N d
    exact ⟨⟨by nlinarith, hdm⟩, ⟨dvd_mul_right d m, by nlinarith⟩⟩
  · rintro ⟨n, d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h
    ext <;> simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨d, m⟩ h
    simp only [mem_sigma, mem_Icc] at h
    ext <;> simp [Nat.mul_div_cancel_left m (by omega : 0 < d)]
  · rintro ⟨n, d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h
    have hnd : n = d * (n / d) := (Nat.mul_div_cancel' h.2.1).symm
    conv_lhs => rw [hnd]
    rw [chi_mul, Nat.cast_mul]
    ring

lemma sum_chi_vonMangoldt_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 N, chi d * Λ d / (d : ℝ) ≤ 26 := by
  have hS : (1 / 2 : ℝ) ≤ S_chi N := S_chi_ge N hN
  have hT := abs_T_chi_le N
  have herr : |∑ d ∈ Icc 1 N, (chi d * Λ d / (d : ℝ)) * (S_chi (N / d) - S_chi N)| ≤ 12 := by
    calc |∑ d ∈ Icc 1 N, (chi d * Λ d / (d : ℝ)) * (S_chi (N / d) - S_chi N)|
        ≤ ∑ d ∈ Icc 1 N, |(chi d * Λ d / (d : ℝ)) * (S_chi (N / d) - S_chi N)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 N, Λ d * (2 / (N : ℝ)) := by
          refine sum_le_sum (fun d hd => ?_)
          simp only [mem_Icc] at hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
          have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
          have hNd1 : 1 ≤ N / d := Nat.div_pos hd.2 hd.1
          have hNdle : N / d ≤ N := Nat.div_le_self N d
          have hSsub := abs_S_chi_sub_le hNd1 hNdle
          rw [abs_sub_comm] at hSsub
          have hdiv : (1 : ℝ) / ((N / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (N : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < N / d by omega)) hN0]
            have h1 : N < d * (N / d + 1) := by
              have := Nat.div_add_mod N d
              have := Nat.mod_lt N (show 0 < d by omega)
              nlinarith
            have h2 : (N : ℝ) ≤ 2 * (d : ℝ) * ((N / d : ℕ) : ℝ) := by
              have h3 : N ≤ 2 * d * (N / d) := by nlinarith
              exact_mod_cast h3
            linarith
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_pos hd0]
          calc |chi d| * Λ d / (d : ℝ) * |S_chi (N / d) - S_chi N|
              ≤ 1 * Λ d / (d : ℝ) * (2 * (d : ℝ) / (N : ℝ)) := by
                gcongr
                · exact abs_chi_le_one d
                · exact le_trans hSsub hdiv
            _ = Λ d * (2 / (N : ℝ)) := by field_simp
      _ = (2 / (N : ℝ)) * ∑ d ∈ Icc 1 N, Λ d := by rw [← sum_mul, mul_comm]
      _ ≤ (2 / (N : ℝ)) * (6 * (N : ℝ)) := by
          have hpsi : ∑ d ∈ Icc 1 N, Λ d ≤ 6 * (N : ℝ) := by
            have h1 := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (by positivity)
            rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h1
            have hsub : ∑ d ∈ Icc 1 N, Λ d ≤ ∑ d ∈ Icc 0 N, Λ d :=
              sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (Nat.zero_le 1) le_rfl)
                (fun _ _ _ => vonMangoldt_nonneg)
            have hlog4 : Real.log 4 ≤ 2 := by
              have : (4 : ℝ) ≤ Real.exp 2 := by
                have h2 := Real.exp_one_gt_d9
                rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
                nlinarith
              rw [← Real.log_exp 2]
              exact Real.log_le_log (by norm_num) this
            nlinarith
          gcongr
      _ = 12 := by field_simp; ring
  have hdecomp : S_chi N * ∑ d ∈ Icc 1 N, chi d * Λ d / (d : ℝ) =
      T_chi N - ∑ d ∈ Icc 1 N, (chi d * Λ d / (d : ℝ)) * (S_chi (N / d) - S_chi N) := by
    rw [T_chi_eq_sum_vonMangoldt, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun d _ => by ring)
  have hprod : S_chi N * ∑ d ∈ Icc 1 N, chi d * Λ d / (d : ℝ) ≤ 13 := by
    linarith [(abs_le.mp hT).2, (abs_le.mp herr).1]
  nlinarith

lemma log_sub_one_le_sum_vonMangoldt_div (N : ℕ) (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfact : (N : ℝ) * Real.log N - (N : ℝ) ≤ ∑ n ∈ Icc 1 N, Real.log n := by
    have hexp : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp N := by
      have h1 := Real.sum_le_exp_of_nonneg (x := (N : ℝ)) (by positivity) (N + 1)
      have h2 : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ ∑ i ∈ range (N + 1), (N : ℝ) ^ i / (i.factorial : ℝ) :=
        single_le_sum (f := fun i => (N : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity)
          (mem_range.mpr (Nat.lt_succ_self N))
      exact le_trans h2 h1
    have hlog := Real.log_le_log (by positivity) hexp
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
    have hlog_fact : Real.log (N.factorial : ℝ) = ∑ n ∈ Icc 1 N, Real.log n := by
      have hprod : (N.factorial : ℝ) = ∏ n ∈ Icc 1 N, (n : ℝ) := by
        clear hN hN0 hexp hlog
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Nat.factorial_succ, Nat.cast_mul, ih, show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
            ext x; simp only [mem_Icc, mem_insert]; omega]
          rw [prod_insert (by simp)]
      rw [hprod, Real.log_prod (fun n hn => by simp only [mem_Icc] at hn; exact_mod_cast (show n ≠ 0 by omega))]
    linarith
  have hsum_eq : ∑ n ∈ Icc 1 N, Real.log n = ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
    have h1 : ∀ n ∈ Icc 1 N, Real.log n = ∑ d ∈ n.divisors, Λ d := fun n _ => (vonMangoldt_sum).symm
    rw [sum_congr rfl h1, sum_sigma']
    have h2 : ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) =
        ∑ d ∈ Icc 1 N, ∑ _m ∈ Icc 1 (N / d), Λ d := by
      refine sum_congr rfl (fun d _ => by simp [mul_comm])
    rw [h2, sum_sigma']
    refine sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun q => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ h
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos h.2.1 (by omega)
      have hnd : d ≤ n := Nat.le_of_dvd (by omega) h.2.1
      exact ⟨⟨hd0, le_trans hnd h.1.2⟩, ⟨Nat.div_pos hnd hd0, Nat.div_le_div_right h.1.2⟩⟩
    · rintro ⟨d, m⟩ h
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
      have hdm : d * m ≤ N := le_trans (Nat.mul_le_mul_left d h.2.2) (Nat.mul_div_le N d)
      exact ⟨⟨by nlinarith, hdm⟩, ⟨dvd_mul_right d m, by nlinarith⟩⟩
    · rintro ⟨n, d⟩ h
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h
      ext <;> simp [Nat.mul_div_cancel' h.2.1]
    · rintro ⟨d, m⟩ h
      simp only [mem_sigma, mem_Icc] at h
      ext <;> simp [Nat.mul_div_cancel_left m (by omega : 0 < d)]
    · rintro ⟨n, d⟩ _; rfl
  have hle : ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum (fun d hd => ?_)
    simp only [mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd0]
      exact_mod_cast Nat.div_mul_le_self N d
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv vonMangoldt_nonneg
      _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hcomb : (N : ℝ) * (Real.log N - 1) ≤ (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by linarith
  exact le_of_mul_le_mul_left hcomb hN0

lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : (p ^ k).minFac = p := by
  have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  have hpr : (p ^ k).minFac.Prime := Nat.minFac_prime (by
    have := hp.one_lt
    have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
    omega)
  exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hdvd)

/-- Non-prime von Mangoldt contribution: `∑_{d ∈ Icc 1 N, ¬ d.Prime} Λ d / d ≤ 8`. -/
lemma sum_not_prime_vonMangoldt_div_le (N : ℕ) :
    ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) ≤ 8 := by
  -- Map each non-prime prime-power d to ⟨d.minFac, d.factorization d.minFac⟩
  let S := ((Icc 1 N).filter (fun d => ¬ d.Prime)).filter (fun d => IsPrimePow d)
  have hS_eq : ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) =
      ∑ d ∈ S, Λ d / (d : ℝ) := by
    symm
    refine sum_subset (filter_subset _ _) (fun d hd hnd => ?_)
    have hnp : ¬ IsPrimePow d := fun h => hnd (mem_filter.mpr ⟨hd, h⟩)
    simp [vonMangoldt_apply, hnp]
  rw [hS_eq]
  have h1 : ∑ d ∈ S, Λ d / (d : ℝ) ≤
      ∑ p ∈ Icc 2 N, ∑ k ∈ Icc 2 (N + 2), Real.log p / ((p : ℝ) ^ k) := by
    rw [sum_sigma']
    let g : ℕ → Σ _ : ℕ, ℕ := fun d => ⟨d.minFac, d.factorization d.minFac⟩
    have hmap : ∀ d ∈ S, g d ∈ (Icc 2 N).sigma (fun _ => Icc 2 (N + 2)) := by
      intro d hd
      simp only [S, mem_filter, mem_Icc, mem_sigma, g] at hd ⊢
      obtain ⟨p, k, hp, hk, rfl⟩ := hd.2
      have hmin : (p ^ k).minFac = p := minFac_prime_pow hp.nat_prime (by omega)
      have hfac : (p ^ k).factorization p = k := by
        rw [Nat.Prime.factorization_pow hp.nat_prime]; simp
      rw [hmin, hfac]
      have hp2 : 2 ≤ p := hp.nat_prime.two_le
      have hk2 : 2 ≤ k := by
        by_contra h
        have hk1 : k = 1 := by omega
        subst hk1; simp [hp.nat_prime] at hd
      have hpN : p ≤ N := le_trans (Nat.le_self_pow (by omega) p) hd.1.1.2
      have hkN : k ≤ N + 2 := by
        have : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
        have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
        omega
      exact ⟨⟨hp2, hpN⟩, ⟨hk2, hkN⟩⟩
    have hinj : Set.InjOn g S := by
      intro d₁ hd₁ d₂ hd₂ heq
      simp only [S, mem_filter, mem_coe] at hd₁ hd₂
      obtain ⟨p₁, k₁, hp₁, hk₁, rfl⟩ := hd₁.2
      obtain ⟨p₂, k₂, hp₂, hk₂, rfl⟩ := hd₂.2
      have hmin₁ : (p₁ ^ k₁).minFac = p₁ := minFac_prime_pow hp₁.nat_prime (by omega)
      have hmin₂ : (p₂ ^ k₂).minFac = p₂ := minFac_prime_pow hp₂.nat_prime (by omega)
      have hfac₁ : (p₁ ^ k₁).factorization p₁ = k₁ := by rw [Nat.Prime.factorization_pow hp₁.nat_prime]; simp
      have hfac₂ : (p₂ ^ k₂).factorization p₂ = k₂ := by rw [Nat.Prime.factorization_pow hp₂.nat_prime]; simp
      simp only [g, hmin₁, hmin₂, hfac₁, hfac₂, Sigma.mk.inj_iff, heq_eq_eq] at heq
      rw [heq.1, heq.2]
    have hval : ∀ d ∈ S, Λ d / (d : ℝ) = Real.log (g d).1 / (((g d).1 : ℝ) ^ (g d).2) := by
      intro d hd
      simp only [S, mem_filter] at hd
      obtain ⟨p, k, hp, hk, rfl⟩ := hd.2
      have hmin : (p ^ k).minFac = p := minFac_prime_pow hp.nat_prime (by omega)
      have hfac : (p ^ k).factorization p = k := by rw [Nat.Prime.factorization_pow hp.nat_prime]; simp
      simp only [g, hmin, hfac]
      rw [vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp.nat_prime]
      push_cast; rfl
    calc ∑ d ∈ S, Λ d / (d : ℝ)
        = ∑ d ∈ S, Real.log (g d).1 / (((g d).1 : ℝ) ^ (g d).2) := sum_congr rfl hval
      _ = ∑ x ∈ S.image g, Real.log x.1 / ((x.1 : ℝ) ^ x.2) :=
          (sum_image (f := fun x : Σ _ : ℕ, ℕ => Real.log x.1 / ((x.1 : ℝ) ^ x.2)) hinj).symm
      _ ≤ ∑ x ∈ (Icc 2 N).sigma (fun _ => Icc 2 (N + 2)), Real.log x.1 / ((x.1 : ℝ) ^ x.2) := by
          refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) (fun x hx _ => ?_)
          simp only [mem_sigma, mem_Icc] at hx
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x.1 by omega))) (by positivity)
  have h2 : ∑ p ∈ Icc 2 N, ∑ k ∈ Icc 2 (N + 2), Real.log p / ((p : ℝ) ^ k) ≤
      ∑ p ∈ Icc 2 N, 8 * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) := by
    refine sum_le_sum (fun p hp => ?_)
    simp only [mem_Icc] at hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hgeom : ∑ k ∈ Icc 2 (N + 2), (1 : ℝ) / ((p : ℝ) ^ k) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hshift : ∑ k ∈ Icc 2 (N + 2), (1 : ℝ) / ((p : ℝ) ^ k) =
          (1 / (p : ℝ) ^ 2) * ∑ j ∈ range (N + 1), ((p : ℝ)⁻¹) ^ j := by
        rw [mul_sum]
        symm
        refine sum_nbij' (fun j => j + 2) (fun k => k - 2) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
        · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
        · intro j _; omega
        · intro k hk; simp only [mem_Icc] at hk; omega
        · intro j _; rw [pow_add, inv_pow]; ring
      rw [hshift, geom_sum_eq (by exact ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
      have h1m : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
      have hnum : (p : ℝ)⁻¹ ^ (N + 1) - 1 ≥ -1 := by
        have : 0 ≤ (p : ℝ)⁻¹ ^ (N + 1) := by positivity
        linarith
      have hden : (p : ℝ)⁻¹ - 1 < 0 := by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]
      have hle : ((p : ℝ)⁻¹ ^ (N + 1) - 1) / ((p : ℝ)⁻¹ - 1) ≤ 1 / (1 - (p : ℝ)⁻¹) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
        rw [div_le_div_iff_of_pos_right (by linarith : 0 < 1 - (p : ℝ)⁻¹)]
        have : 0 ≤ (p : ℝ)⁻¹ ^ (N + 1) := by positivity
        linarith
      calc (1 / (p : ℝ) ^ 2) * (((p : ℝ)⁻¹ ^ (N + 1) - 1) / ((p : ℝ)⁻¹ - 1))
          ≤ (1 / (p : ℝ) ^ 2) * (1 / (1 - (p : ℝ)⁻¹)) := by gcongr
        _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [h1m]; field_simp
    have hlogp : Real.log p ≤ 2 * Real.sqrt p := by
      have hsq : Real.log (Real.sqrt p) ≤ Real.sqrt p - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      rw [Real.log_sqrt (by linarith)] at hsq
      linarith
    have htele : Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) := by
      have hp1_nat : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
      rw [hp1_nat]
      have hs1 : 0 < Real.sqrt ((p : ℝ) - 1) := Real.sqrt_pos.mpr hp1
      have hs2 : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
      have hdiff : 1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt p =
          1 / (Real.sqrt ((p : ℝ) - 1) * Real.sqrt p * (Real.sqrt p + Real.sqrt ((p : ℝ) - 1))) := by
        have hsqdiff : (Real.sqrt p - Real.sqrt ((p : ℝ) - 1)) * (Real.sqrt p + Real.sqrt ((p : ℝ) - 1)) = 1 := by
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ p), Real.sq_sqrt hp1.le]
        field_simp
        nlinarith
      rw [hdiff]
      have hle_sqrt : Real.sqrt ((p : ℝ) - 1) ≤ Real.sqrt p := Real.sqrt_le_sqrt (by linarith)
      have hden_le : Real.sqrt ((p : ℝ) - 1) * Real.sqrt p * (Real.sqrt p + Real.sqrt ((p : ℝ) - 1)) ≤
          2 * (p : ℝ) * Real.sqrt p := by
        have : Real.sqrt ((p : ℝ) - 1) * Real.sqrt p ≤ p := by
          calc Real.sqrt ((p : ℝ) - 1) * Real.sqrt p ≤ Real.sqrt p * Real.sqrt p := by gcongr
            _ = p := Real.mul_self_sqrt (by linarith)
        nlinarith
      have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      calc Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ (2 * Real.sqrt p) / ((p : ℝ) * ((p : ℝ) / 2)) := by
            gcongr
        _ = 4 / ((p : ℝ) * Real.sqrt p) := by
            have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ p)
            field_simp; linarith
        _ = 8 / (2 * (p : ℝ) * Real.sqrt p) := by ring
        _ ≤ 8 / (Real.sqrt ((p : ℝ) - 1) * Real.sqrt p * (Real.sqrt p + Real.sqrt ((p : ℝ) - 1))) := by
            gcongr
        _ = 8 * (1 / (Real.sqrt ((p : ℝ) - 1) * Real.sqrt p * (Real.sqrt p + Real.sqrt ((p : ℝ) - 1)))) := by ring
    calc ∑ k ∈ Icc 2 (N + 2), Real.log p / ((p : ℝ) ^ k)
        = Real.log p * ∑ k ∈ Icc 2 (N + 2), (1 : ℝ) / ((p : ℝ) ^ k) := by
          rw [mul_sum]; refine sum_congr rfl (fun k _ => by ring)
      _ ≤ Real.log p * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          gcongr
      _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
      _ ≤ 8 * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) := htele
  have h3 : ∑ p ∈ Icc 2 N, 8 * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) ≤ 8 := by
    rw [← mul_sum]
    have htele_eq : ∀ n, 1 ≤ n → ∑ p ∈ Icc 2 n, (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) =
        1 - 1 / Real.sqrt n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp), ih (by omega)]
          simp only [Nat.add_sub_cancel]
          ring
    by_cases hN1 : 1 ≤ N
    · rw [htele_eq N hN1]
      have : 0 ≤ 1 / Real.sqrt N := by positivity
      linarith
    · have hN0 : N = 0 := by omega
      subst hN0; simp
  exact le_trans h1 (le_trans h2 h3)

lemma sum_primes5_log_div_ge (N : ℕ) (hN : 1 ≤ N) :
    Real.log N - 45 ≤ 2 * ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 6 = 5), Real.log p / (p : ℝ) := by
  have h1 := log_sub_one_le_sum_vonMangoldt_div N hN
  have h2 := sum_chi_vonMangoldt_div_le N hN
  have hdiff : Real.log N - 27 ≤ ∑ d ∈ Icc 1 N, (1 - chi d) * Λ d / (d : ℝ) := by
    have heq : ∑ d ∈ Icc 1 N, (1 - chi d) * Λ d / (d : ℝ) =
        (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) - ∑ d ∈ Icc 1 N, chi d * Λ d / (d : ℝ) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl (fun d _ => by ring)
    linarith
  have hsplit : ∑ d ∈ Icc 1 N, (1 - chi d) * Λ d / (d : ℝ) =
      (∑ d ∈ (Icc 1 N).filter (fun d => d.Prime), (1 - chi d) * Λ d / (d : ℝ)) +
      (∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), (1 - chi d) * Λ d / (d : ℝ)) :=
    (sum_filter_add_sum_filter_not (Icc 1 N) (fun d => d.Prime) _).symm
  have hnonprime : ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), (1 - chi d) * Λ d / (d : ℝ) ≤ 16 := by
    calc ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), (1 - chi d) * Λ d / (d : ℝ)
        ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), 2 * (Λ d / (d : ℝ)) := by
          refine sum_le_sum (fun d _ => ?_)
          have hchi : 1 - chi d ≤ 2 := by linarith [(abs_le.mp (abs_chi_le_one d)).1]
          have hnn : 0 ≤ Λ d / (d : ℝ) := div_nonneg vonMangoldt_nonneg (by positivity)
          calc (1 - chi d) * Λ d / (d : ℝ) = (1 - chi d) * (Λ d / (d : ℝ)) := by ring
            _ ≤ 2 * (Λ d / (d : ℝ)) := mul_le_mul_of_nonneg_right hchi hnn
      _ = 2 * ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 2 * 8 := by linarith [sum_not_prime_vonMangoldt_div_le N]
      _ = 16 := by norm_num
  have hprime : ∑ d ∈ (Icc 1 N).filter (fun d => d.Prime), (1 - chi d) * Λ d / (d : ℝ) ≤
      2 + 2 * ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 6 = 5), Real.log p / (p : ℝ) := by
    rw [← sum_filter_add_sum_filter_not ((Icc 1 N).filter (fun d => d.Prime)) (fun d => d % 6 = 5)]
    have h5 : ∑ d ∈ ((Icc 1 N).filter (fun d => d.Prime)).filter (fun d => d % 6 = 5),
        (1 - chi d) * Λ d / (d : ℝ) =
        2 * ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 6 = 5), Real.log p / (p : ℝ) := by
      rw [filter_filter, mul_sum]
      refine sum_congr rfl (fun p hp => ?_)
      simp only [mem_filter] at hp
      have hchi : chi p = -1 := by unfold chi; rw [hp.2.2]; norm_num
      rw [hchi, vonMangoldt_apply_prime hp.2.1]; ring
    have hnot5 : ∑ d ∈ ((Icc 1 N).filter (fun d => d.Prime)).filter (fun d => ¬ d % 6 = 5),
        (1 - chi d) * Λ d / (d : ℝ) ≤ 2 := by
      have hsub : ((Icc 1 N).filter (fun d => d.Prime)).filter (fun d => ¬ d % 6 = 5) ⊆
          {2, 3} ∪ ((Icc 1 N).filter (fun d => d.Prime ∧ d % 6 = 1)) := by
        intro d hd
        simp only [mem_filter, mem_Icc, mem_union, mem_insert, mem_singleton] at hd ⊢
        have hp := hd.1.2
        have hmod := Nat.mod_lt d (by norm_num : 0 < 6)
        have h23 : d = 2 ∨ d = 3 ∨ d % 6 = 1 := by
          by_cases hd2 : d = 2
          · exact Or.inl hd2
          · by_cases hd3 : d = 3
            · exact Or.inr (Or.inl hd3)
            · right; right
              have hnd2 : ¬ 2 ∣ d := fun h => hd2 ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by omega)).symm
              have hnd3 : ¬ 3 ∣ d := fun h => hd3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by omega)).symm
              omega
        rcases h23 with rfl | rfl | h1
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hd.1.1, hp, h1⟩
      calc ∑ d ∈ ((Icc 1 N).filter (fun d => d.Prime)).filter (fun d => ¬ d % 6 = 5),
            (1 - chi d) * Λ d / (d : ℝ)
          ≤ ∑ d ∈ ({2, 3} ∪ ((Icc 1 N).filter (fun d => d.Prime ∧ d % 6 = 1))),
            (1 - chi d) * Λ d / (d : ℝ) := by
              refine sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => ?_)
              have hchi : 0 ≤ 1 - chi d := by linarith [(abs_le.mp (abs_chi_le_one d)).2]
              exact div_nonneg (mul_nonneg hchi vonMangoldt_nonneg) (by positivity)
        _ = (∑ d ∈ ({2, 3} : Finset ℕ), (1 - chi d) * Λ d / (d : ℝ)) +
            (∑ d ∈ (Icc 1 N).filter (fun d => d.Prime ∧ d % 6 = 1), (1 - chi d) * Λ d / (d : ℝ)) := by
              rw [sum_union]
              rw [disjoint_left]
              intro d hd1 hd2
              simp only [mem_insert, mem_singleton, mem_filter] at hd1 hd2
              omega
        _ ≤ 2 + 0 := by
            have hmod1 : ∑ d ∈ (Icc 1 N).filter (fun d => d.Prime ∧ d % 6 = 1), (1 - chi d) * Λ d / (d : ℝ) = 0 := by
              refine sum_eq_zero (fun d hd => ?_)
              simp only [mem_filter] at hd
              have hchi : chi d = 1 := by unfold chi; rw [hd.2.2]; norm_num
              simp [hchi]
            rw [hmod1]
            have h23_le : ∑ d ∈ ({2, 3} : Finset ℕ), (1 - chi d) * Λ d / (d : ℝ) ≤ 2 := by
              rw [sum_pair (by norm_num)]
              have hc2 : chi 2 = 0 := by simp [chi]
              have hc3 : chi 3 = 0 := by simp [chi]
              rw [hc2, hc3, vonMangoldt_apply_prime Nat.prime_two, vonMangoldt_apply_prime Nat.prime_three]
              have hl2 : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hl3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
              norm_num at hl2 hl3 ⊢
              linarith
            linarith
        _ = 2 := by norm_num
    linarith
  linarith

lemma primes5_infinite : (Set.ofPred (fun p => p.Prime ∧ p % 6 = 5)).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  -- Choose N large enough that log N - 45 > 2 * ∑_{p ≤ n} log p / p
  let B : ℝ := 2 * ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p % 6 = 5), Real.log p / (p : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (n : ℝ) (Real.exp (B + 46)))
  have hNn : n < N := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hlogN : B + 46 < Real.log N := by
    have hexp : Real.exp (B + 46) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    rw [← Real.log_exp (B + 46)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  have hge := sum_primes5_log_div_ge N hN1
  -- So the filter on Icc 1 N cannot be a subset of Icc 1 n
  by_contra h
  push Not at h
  have hsub : (Icc 1 N).filter (fun p => p.Prime ∧ p % 6 = 5) ⊆ (Icc 1 n).filter (fun p => p.Prime ∧ p % 6 = 5) := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, h p hp.2⟩, hp.2⟩
  have hle : ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 6 = 5), Real.log p / (p : ℝ) ≤
      ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p % 6 = 5), Real.log p / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by
      simp only [mem_filter, mem_Icc] at hp
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.1.1)) (by positivity))
  linarith

/-- Exponential upper bound on the `k`-th prime `≡ 5 (mod 6)`. -/
lemma q_le_exp (k : ℕ) :
    (Nat.nth (fun p => p.Prime ∧ p % 6 = 5) k : ℝ) ≤ Real.exp 80 * (100 / 94 : ℝ) ^ k := by
  set qk := Nat.nth (fun p => p.Prime ∧ p % 6 = 5) k
  have hqk_mem : qk.Prime ∧ qk % 6 = 5 := Nat.nth_mem_of_infinite primes5_infinite k
  have hqk1 : 1 ≤ qk := hqk_mem.1.one_le
  have hcard : ((Icc 1 qk).filter (fun p => p.Prime ∧ p % 6 = 5)).card = k + 1 := by
    have hcount := Nat.count_nth_of_infinite primes5_infinite k
    rw [Nat.count_eq_card_filter_range] at hcount
    have hsucc : ((range (qk + 1)).filter (fun p => p.Prime ∧ p % 6 = 5)).card = k + 1 := by
      rw [range_add_one, filter_insert, if_pos hqk_mem, card_insert_of_notMem (by simp), hcount]
    rw [← hsucc]
    congr 1
    ext p
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨hp.1.one_le, by omega⟩, hp⟩
  have hge := sum_primes5_log_div_ge qk hqk1
  -- Split the sum at p < 200 and 200 ≤ p
  let S := (Icc 1 qk).filter (fun p => p.Prime ∧ p % 6 = 5)
  have hsplit : ∑ p ∈ S, Real.log p / (p : ℝ) =
      (∑ p ∈ S.filter (fun p => p < 200), Real.log p / (p : ℝ)) +
      (∑ p ∈ S.filter (fun p => ¬ p < 200), Real.log p / (p : ℝ)) :=
    (sum_filter_add_sum_filter_not S (fun p => p < 200) _).symm
  have hsmall : ∑ p ∈ S.filter (fun p => p < 200), Real.log p / (p : ℝ) ≤ 17 := by
    have hsub : S.filter (fun p => p < 200) ⊆ (range 200).filter (fun p => p % 6 = 5) := by
      intro p hp
      simp only [S, mem_filter, mem_range] at hp ⊢
      exact ⟨hp.2, hp.1.2.2⟩
    have hcard200 : ((range 200).filter (fun p => p % 6 = 5)).card = 33 := by decide
    calc ∑ p ∈ S.filter (fun p => p < 200), Real.log p / (p : ℝ)
        ≤ ∑ _p ∈ S.filter (fun p => p < 200), (1 / 2 : ℝ) := by
          refine sum_le_sum (fun p hp => ?_)
          simp only [S, mem_filter, mem_Icc] at hp
          have hp5 : (5 : ℝ) ≤ p := by
            have : 5 ≤ p := by
              have := hp.1.2.2
              have := hp.1.2.1.two_le
              omega
            exact_mod_cast this
          have hanti := log_div_anti (by linarith : (3 : ℝ) ≤ 5) hp5
          have h5 : Real.log 5 / 5 ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
            have : (5 : ℝ) ^ 2 ≤ Real.exp 5 := by
              have h1 := Real.exp_one_gt_d9
              have h5e : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
              rw [h5e]
              have : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := by gcongr; linarith
              norm_num at this ⊢; linarith
            have hlog := Real.log_le_log (by norm_num) this
            rw [Real.log_pow, Real.log_exp] at hlog
            push_cast at hlog; linarith
          exact le_trans hanti h5
      _ = ((S.filter (fun p => p < 200)).card : ℝ) * (1 / 2) := by simp
      _ ≤ (33 : ℝ) * (1 / 2) := by
          have : (S.filter (fun p => p < 200)).card ≤ 33 := by
            rw [← hcard200]; exact card_le_card hsub
          gcongr; exact_mod_cast this
      _ ≤ 17 := by norm_num
  have hlarge : ∑ p ∈ S.filter (fun p => ¬ p < 200), Real.log p / (p : ℝ) ≤ (3 / 100 : ℝ) * (k + 1) := by
    calc ∑ p ∈ S.filter (fun p => ¬ p < 200), Real.log p / (p : ℝ)
        ≤ ∑ _p ∈ S.filter (fun p => ¬ p < 200), (3 / 100 : ℝ) := by
          refine sum_le_sum (fun p hp => ?_)
          simp only [mem_filter] at hp
          have hp200 : (200 : ℝ) ≤ p := by exact_mod_cast (show 200 ≤ p by omega)
          have hanti := log_div_anti (by norm_num : (3 : ℝ) ≤ 200) hp200
          have h200 : Real.log 200 / 200 ≤ 3 / 100 := by
            rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
            have : (200 : ℝ) ≤ Real.exp 6 := by
              have h1 := Real.exp_one_gt_d9
              have h6e : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
              rw [h6e]
              have : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := by gcongr; linarith
              norm_num at this ⊢; linarith
            have hlog := Real.log_le_log (by norm_num) this
            rw [Real.log_exp] at hlog
            linarith
          exact le_trans hanti h200
      _ = ((S.filter (fun p => ¬ p < 200)).card : ℝ) * (3 / 100) := by simp
      _ ≤ (k + 1 : ℝ) * (3 / 100) := by
          have : (S.filter (fun p => ¬ p < 200)).card ≤ k + 1 := by
            rw [← hcard]; exact card_filter_le _ _
          gcongr; exact_mod_cast this
      _ = (3 / 100 : ℝ) * (k + 1) := by ring
  have hlog_le : Real.log qk ≤ 80 + (6 / 100 : ℝ) * k := by linarith
  have hqk_pos : (0 : ℝ) < (qk : ℝ) := by exact_mod_cast (show 0 < qk by omega)
  have hexp_le : (qk : ℝ) ≤ Real.exp (80 + (6 / 100 : ℝ) * k) := by
    rw [← Real.exp_log hqk_pos]
    exact Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_add, mul_comm (6 / 100 : ℝ) (k : ℝ), Real.exp_nat_mul] at hexp_le
  have hbase : Real.exp (6 / 100 : ℝ) ≤ 100 / 94 := by
    have h1 := Real.add_one_le_exp (- (6 / 100 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < Real.exp (6 / 100 : ℝ) := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  exact le_trans hexp_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hbase k) (Real.exp_pos _).le)

end Prime5Bound


open PowerSeries Finset Filter

section TailBound

/-- Cauchy product of `∑ r^n` with itself gives `∑ (j + 1) * r^j = 1 / (1 - r)^2`. -/
lemma summable_and_tsum_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) * r ^ j) ∧
      ∑' j : ℕ, ((j : ℝ) + 1) * r ^ j = 1 / (1 - r) ^ 2 := by
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hnorm : Summable (fun n : ℕ => ‖r ^ n‖) := by
    simpa [Real.norm_of_nonneg (pow_nonneg hr0 _)] using hgeom
  have hprod := summable_sum_mul_antidiagonal_of_summable_norm' hnorm hgeom hnorm hgeom
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm
  have hsimp : (fun j : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, r ^ p.1 * r ^ p.2) =
      fun j : ℕ => ((j : ℝ) + 1) * r ^ j := by
    ext j
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal j, r ^ p.1 * r ^ p.2 = r ^ j := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← pow_add, hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast; rfl
  rw [hsimp] at hprod htsum
  refine ⟨hprod, ?_⟩
  rw [← htsum, tsum_geometric_of_lt_one hr0 hr1]
  have h1r : 1 - r ≠ 0 := by linarith
  field_simp

lemma coeff_D_eq_neg_tsum {q : ℕ → ℕ} {L : ℝ} {D : PowerSeries ℝ}
    (hL1 : -1.24067 < L) (hL2 : L ≤ -1.24066)
    (hfactor : (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n : ℚ))))
    (hD : Summable (fun n => ‖coeff n D‖))
    (hq_exp : ∀ k, (q k : ℝ) ≤ Real.exp 80 * (100 / 94 : ℝ) ^ k)
    (m : ℕ) :
    coeff m D = - ∑' k, (q (m + 1 + k) : ℝ) * (L⁻¹) ^ (m + 1 + k) := by
  have hrec : ∀ n, coeff (n + 1) D - coeff n D = (q (n + 1) : ℝ) * (L⁻¹) ^ (n + 1) := by
    intro n
    have h := congrArg (coeff (n + 1)) hfactor
    simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_rescale, coeff_map, coeff_mk] at h
    rw [h]; simp [mul_comm]
  have hpart : ∀ N, coeff (m + N) D - coeff m D =
      ∑ k ∈ range N, (q (m + 1 + k) : ℝ) * (L⁻¹) ^ (m + 1 + k) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ← ih]
      have := hrec (m + N)
      have h1 : m + (N + 1) = m + N + 1 := by omega
      have h2 : m + 1 + N = m + N + 1 := by omega
      rw [h1, h2]; linarith
  have hLinv_abs : |L⁻¹| ≤ 1 / 1.24066 := by
    rw [abs_inv, abs_of_neg (by linarith), one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hsum_q : Summable (fun k => (q (m + 1 + k) : ℝ) * (L⁻¹) ^ (m + 1 + k)) := by
    refine Summable.of_norm ?_
    have hrho0 : (0 : ℝ) ≤ (100 / 94 : ℝ) * (1 / 1.24066) := by positivity
    have hrho1 : (100 / 94 : ℝ) * (1 / 1.24066) < 1 := by norm_num
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one hrho0 hrho1).mul_left (Real.exp 80 * ((100 / 94 : ℝ) * (1 / 1.24066)) ^ (m + 1)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    calc (q (m + 1 + k) : ℝ) * |L⁻¹| ^ (m + 1 + k)
        ≤ (Real.exp 80 * (100 / 94 : ℝ) ^ (m + 1 + k)) * (1 / 1.24066 : ℝ) ^ (m + 1 + k) := by
          gcongr; exact hq_exp _
      _ = Real.exp 80 * ((100 / 94 : ℝ) * (1 / 1.24066)) ^ (m + 1) * ((100 / 94 : ℝ) * (1 / 1.24066)) ^ k := by
          rw [mul_assoc, ← mul_pow, pow_add]; ring
  have hlim1 : Tendsto (fun N => coeff (m + N) D - coeff m D) atTop (nhds (0 - coeff m D)) := by
    have h0 : Tendsto (fun n => coeff n D) atTop (nhds 0) := (hD.of_norm).tendsto_atTop_zero
    have hshift : Tendsto (fun N => coeff (m + N) D) atTop (nhds 0) := by
      have := h0.comp (tendsto_add_atTop_nat m)
      simpa [Function.comp_def, add_comm] using this
    exact hshift.sub tendsto_const_nhds
  have hlim2 : Tendsto (fun N => ∑ k ∈ range N, (q (m + 1 + k) : ℝ) * (L⁻¹) ^ (m + 1 + k))
      atTop (nhds (∑' k, (q (m + 1 + k) : ℝ) * (L⁻¹) ^ (m + 1 + k))) :=
    hsum_q.hasSum.tendsto_sum_nat
  have heq : 0 - coeff m D = ∑' k, (q (m + 1 + k) : ℝ) * (L⁻¹) ^ (m + 1 + k) := by
    simp_rw [← hpart] at hlim2
    exact tendsto_nhds_unique hlim1 hlim2
  linarith

lemma tsum_norm_coeff_D_tail_le {q : ℕ → ℕ} {L : ℝ} {D : PowerSeries ℝ}
    (hL1 : -1.24067 < L) (hL2 : L ≤ -1.24066)
    (hfactor : (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n : ℚ))))
    (hD : Summable (fun n => ‖coeff n D‖))
    (hq_mono : Monotone q)
    (hq600 : q 600 ≤ 10000)
    (hq_exp : ∀ k, (q k : ℝ) ≤ Real.exp 80 * (100 / 94 : ℝ) ^ k) :
    ∑' m, ‖coeff (80 + m) D‖ ≤ 6 / 100 := by
  set w : ℝ := 1 / 1.24066
  set ρ : ℝ := (100 / 94 : ℝ) * w
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by norm_num [w]
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by norm_num [ρ, w]
  have hLinv_abs : |L⁻¹| ≤ w := by
    rw [abs_inv, abs_of_neg (by linarith), show w = 1.24066⁻¹ by norm_num [w]]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hterm_le : ∀ m k, (q (81 + m + k) : ℝ) * w ^ (81 + m + k) ≤
      Real.exp 80 * ρ ^ (81 + m + k) := fun m k => by
    calc (q (81 + m + k) : ℝ) * w ^ (81 + m + k)
        ≤ (Real.exp 80 * (100 / 94 : ℝ) ^ (81 + m + k)) * w ^ (81 + m + k) := by
          gcongr; exact hq_exp _
      _ = Real.exp 80 * ρ ^ (81 + m + k) := by rw [mul_assoc, ← mul_pow]
  have hsum_k : ∀ m, Summable (fun k => (q (81 + m + k) : ℝ) * w ^ (81 + m + k)) := fun m =>
    Summable.of_nonneg_of_le (fun _ => by positivity) (hterm_le m)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (Real.exp 80 * ρ ^ (81 + m)) |>.congr
        (fun k => by rw [pow_add]; ring))
  have hm_le : ∀ m, ‖coeff (80 + m) D‖ ≤ ∑' k, (q (81 + m + k) : ℝ) * w ^ (81 + m + k) := by
    intro m
    rw [coeff_D_eq_neg_tsum hL1 hL2 hfactor hD hq_exp (80 + m), norm_neg]
    have hsum_L : Summable (fun k => ‖(q (80 + m + 1 + k) : ℝ) * (L⁻¹) ^ (80 + m + 1 + k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hsum_k m)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
        show 80 + m + 1 + k = 81 + m + k by omega]
      gcongr
    calc ‖∑' k, (q (80 + m + 1 + k) : ℝ) * (L⁻¹) ^ (80 + m + 1 + k)‖
        ≤ ∑' k, ‖(q (80 + m + 1 + k) : ℝ) * (L⁻¹) ^ (80 + m + 1 + k)‖ := norm_tsum_le_tsum_norm hsum_L
      _ ≤ ∑' k, (q (81 + m + k) : ℝ) * w ^ (81 + m + k) := by
          refine hsum_L.tsum_le_tsum (fun k => ?_) (hsum_k m)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
            show 80 + m + 1 + k = 81 + m + k by omega]
          gcongr
  -- Summability of double sum and reindexing by j = m + k
  have hsum_j : Summable (fun j : ℕ => ((j : ℝ) + 1) * (q (81 + j) : ℝ) * w ^ (81 + j)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
      ((summable_and_tsum_succ_mul_pow hρ0 hρ1).1.mul_left (Real.exp 80 * ρ ^ 81))
    calc ((j : ℝ) + 1) * (q (81 + j) : ℝ) * w ^ (81 + j)
        ≤ ((j : ℝ) + 1) * (Real.exp 80 * (100 / 94 : ℝ) ^ (81 + j)) * w ^ (81 + j) := by
          gcongr; exact hq_exp _
      _ = Real.exp 80 * ρ ^ 81 * (((j : ℝ) + 1) * ρ ^ j) := by
          rw [pow_add, pow_add]; simp only [ρ]; ring
  have hdouble : ∑' m, ∑' k, (q (81 + m + k) : ℝ) * w ^ (81 + m + k) ≤
      ∑' j : ℕ, ((j : ℝ) + 1) * (q (81 + j) : ℝ) * w ^ (81 + j) := by
    refine Real.tsum_le_of_sum_range_le (fun _ => tsum_nonneg (fun _ => by positivity)) (fun M => ?_)
    have hM_le : ∑ m ∈ range M, ∑' k, (q (81 + m + k) : ℝ) * w ^ (81 + m + k) =
        ∑' k, ∑ m ∈ range M, (q (81 + m + k) : ℝ) * w ^ (81 + m + k) :=
      (Summable.tsum_finsetSum (fun m _ => hsum_k m)).symm
    rw [hM_le]
    refine Real.tsum_le_of_sum_range_le (fun _ => sum_nonneg (fun _ _ => by positivity)) (fun K => ?_)
    have hfin : ∑ k ∈ range K, ∑ m ∈ range M, (q (81 + m + k) : ℝ) * w ^ (81 + m + k) ≤
        ∑ j ∈ range (M + K), ((j : ℝ) + 1) * (q (81 + j) : ℝ) * w ^ (81 + j) := by
      rw [← sum_product']
      have hsub : range K ×ˢ range M ⊆ (range (M + K)).biUnion (fun j => Finset.HasAntidiagonal.antidiagonal j) := by
        rintro ⟨k, m⟩ h
        simp only [mem_product, mem_range, mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
        exact ⟨k + m, by omega, rfl⟩
      calc ∑ p ∈ range K ×ˢ range M, (q (81 + p.2 + p.1) : ℝ) * w ^ (81 + p.2 + p.1)
          ≤ ∑ p ∈ (range (M + K)).biUnion (fun j => Finset.HasAntidiagonal.antidiagonal j),
              (q (81 + p.2 + p.1) : ℝ) * w ^ (81 + p.2 + p.1) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ j ∈ range (M + K), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
              (q (81 + p.2 + p.1) : ℝ) * w ^ (81 + p.2 + p.1) := by
            refine sum_biUnion (fun j₁ _ j₂ _ hne => ?_)
            change Disjoint _ _
            rw [disjoint_left]
            intro p hp1 hp2
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
            exact hne (hp1.symm.trans hp2)
        _ = ∑ j ∈ range (M + K), ((j : ℝ) + 1) * (q (81 + j) : ℝ) * w ^ (81 + j) := by
            refine sum_congr rfl (fun j _ => ?_)
            have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal j,
                (q (81 + p.2 + p.1) : ℝ) * w ^ (81 + p.2 + p.1) = (q (81 + j) : ℝ) * w ^ (81 + j) := by
              intro p hp; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
              have : 81 + p.2 + p.1 = 81 + j := by omega
              rw [this]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
            push_cast; ring
    exact le_trans hfin (hsum_j.sum_le_tsum (range (M + K)) (fun _ _ => by positivity))
  have hD_shift : Summable (fun m => ‖coeff (80 + m) D‖) := hD.comp_injective (add_right_injective 80)
  have htsum_m : Summable (fun m => ∑' k, (q (81 + m + k) : ℝ) * w ^ (81 + m + k)) := by
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => by positivity)) (fun m => ?_)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (Real.exp 80 * ρ ^ 81 * (1 - ρ)⁻¹))
    calc ∑' k, (q (81 + m + k) : ℝ) * w ^ (81 + m + k)
        ≤ ∑' k, Real.exp 80 * ρ ^ (81 + m) * ρ ^ k :=
          (hsum_k m).tsum_le_tsum (fun k => by
            calc (q (81 + m + k) : ℝ) * w ^ (81 + m + k)
                ≤ Real.exp 80 * ρ ^ (81 + m + k) := hterm_le m k
              _ = Real.exp 80 * ρ ^ (81 + m) * ρ ^ k := by rw [pow_add]; ring)
            ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
      _ = Real.exp 80 * ρ ^ (81 + m) * (1 - ρ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
      _ = Real.exp 80 * ρ ^ 81 * (1 - ρ)⁻¹ * ρ ^ m := by rw [pow_add]; ring
  have hstep1 : ∑' m, ‖coeff (80 + m) D‖ ≤ ∑' j : ℕ, ((j : ℝ) + 1) * (q (81 + j) : ℝ) * w ^ (81 + j) :=
    le_trans (hD_shift.tsum_le_tsum hm_le htsum_m) hdouble
  -- Split ∑' j at 520:
  rw [← hsum_j.sum_add_tsum_nat_add 520] at hstep1
  -- Bound first part (j < 520) by 10000 * w^81 / (1 - w)^2 ≤ 1 / 100
  have hpart1 : ∑ j ∈ range 520, ((j : ℝ) + 1) * (q (81 + j) : ℝ) * w ^ (81 + j) ≤ 2 / 100 := by
    calc ∑ j ∈ range 520, ((j : ℝ) + 1) * (q (81 + j) : ℝ) * w ^ (81 + j)
        ≤ ∑ j ∈ range 520, 10000 * w ^ 81 * (((j : ℝ) + 1) * w ^ j) := by
          refine sum_le_sum (fun j hj => ?_)
          simp only [mem_range] at hj
          have hqj : (q (81 + j) : ℝ) ≤ 10000 := by
            exact_mod_cast le_trans (hq_mono (by omega : 81 + j ≤ 600)) hq600
          rw [pow_add]
          have : ((j : ℝ) + 1) * (q (81 + j) : ℝ) * (w ^ 81 * w ^ j) ≤
              ((j : ℝ) + 1) * 10000 * (w ^ 81 * w ^ j) := by gcongr
          linarith
      _ ≤ ∑' j : ℕ, 10000 * w ^ 81 * (((j : ℝ) + 1) * w ^ j) :=
          ((summable_and_tsum_succ_mul_pow hw0 hw1).1.mul_left _).sum_le_tsum (range 520)
            (fun j _ => by positivity)
      _ = 10000 * w ^ 81 * (1 / (1 - w) ^ 2) := by
          rw [tsum_mul_left, (summable_and_tsum_succ_mul_pow hw0 hw1).2]
      _ ≤ 2 / 100 := by
          have hw_le : w ≤ 8061 / 10000 := by norm_num [w]
          have hw81 : w ^ 81 ≤ (8061 / 10000 : ℝ) ^ 81 := pow_le_pow_left₀ hw0 hw_le 81
          have h1w : (1 - 8061 / 10000 : ℝ) ^ 2 ≤ (1 - w) ^ 2 := by
            have : (1 - 8061 / 10000 : ℝ) ≤ 1 - w := by linarith
            gcongr
          have hpow81 : (8061 / 10000 : ℝ) ^ 81 ≤ 4 / 100000000 := by
            have h9 : (8061 / 10000 : ℝ) ^ 9 ≤ 15 / 100 := by norm_num
            calc (8061 / 10000 : ℝ) ^ 81 = ((8061 / 10000 : ℝ) ^ 9) ^ 9 := by rw [← pow_mul]
              _ ≤ (15 / 100 : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) h9 9
              _ ≤ 4 / 100000000 := by norm_num
          calc 10000 * w ^ 81 * (1 / (1 - w) ^ 2)
              ≤ 10000 * (4 / 100000000) * (1 / (1 - 8061 / 10000 : ℝ) ^ 2) := by
                have hpos1 : (0 : ℝ) < (1 - 8061 / 10000 : ℝ) ^ 2 := by norm_num
                gcongr
                exact le_trans hw81 hpow81
            _ ≤ 2 / 100 := by norm_num
  -- Bound second part (j ≥ 520) by exp 80 * ρ^601 * (520 / (1 - ρ) + 1 / (1 - ρ)^2) ≤ 4 / 100
  have hpart2 : ∑' t : ℕ, (((t + 520 : ℕ) : ℝ) + 1) * (q (81 + (t + 520)) : ℝ) * w ^ (81 + (t + 520)) ≤ 4 / 100 := by
    have hsum_t1 : Summable (fun t : ℕ => (520 : ℝ) * (Real.exp 80 * ρ ^ 601) * ρ ^ t) :=
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
    have hsum_t2 : Summable (fun t : ℕ => (Real.exp 80 * ρ ^ 601) * (((t : ℝ) + 1) * ρ ^ t)) :=
      (summable_and_tsum_succ_mul_pow hρ0 hρ1).1.mul_left _
    calc ∑' t : ℕ, (((t + 520 : ℕ) : ℝ) + 1) * (q (81 + (t + 520)) : ℝ) * w ^ (81 + (t + 520))
        ≤ ∑' t : ℕ, ((520 : ℝ) * (Real.exp 80 * ρ ^ 601) * ρ ^ t +
            (Real.exp 80 * ρ ^ 601) * (((t : ℝ) + 1) * ρ ^ t)) := by
          refine (hsum_j.comp_injective (add_left_injective 520)).tsum_le_tsum (fun t => ?_) (hsum_t1.add hsum_t2)
          have hqt := hq_exp (81 + (t + 520))
          have h1 : (q (81 + (t + 520)) : ℝ) * w ^ (81 + (t + 520)) ≤ Real.exp 80 * ρ ^ 601 * ρ ^ t := by
            calc (q (81 + (t + 520)) : ℝ) * w ^ (81 + (t + 520))
                ≤ (Real.exp 80 * (100 / 94 : ℝ) ^ (81 + (t + 520))) * w ^ (81 + (t + 520)) := by gcongr
              _ = Real.exp 80 * ρ ^ (601 + t) := by
                  rw [mul_assoc, ← mul_pow, show 81 + (t + 520) = 601 + t by omega]
              _ = Real.exp 80 * ρ ^ 601 * ρ ^ t := by rw [pow_add]; ring
          push_cast
          nlinarith
      _ = (520 : ℝ) * (Real.exp 80 * ρ ^ 601) * (1 - ρ)⁻¹ +
          (Real.exp 80 * ρ ^ 601) * (1 / (1 - ρ) ^ 2) := by
          rw [hsum_t1.tsum_add hsum_t2, tsum_mul_left, tsum_mul_left,
            tsum_geometric_of_lt_one hρ0 hρ1, (summable_and_tsum_succ_mul_pow hρ0 hρ1).2]
      _ ≤ 4 / 100 := by
          have hexp80 : Real.exp 80 ≤ (2719 / 1000 : ℝ) ^ 80 := by
            have h1 : Real.exp 1 ≤ 2719 / 1000 := le_trans Real.exp_one_lt_d9.le (by norm_num)
            rw [show (80 : ℝ) = (80 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 80
          have hρ_le : ρ ≤ 858 / 1000 := by norm_num [ρ, w]
          have hρ601 : ρ ^ 601 ≤ (858 / 1000 : ℝ) ^ 600 := by
            calc ρ ^ 601 ≤ (858 / 1000 : ℝ) ^ 601 := pow_le_pow_left₀ hρ0 hρ_le 601
              _ = (858 / 1000 : ℝ) ^ 600 * (858 / 1000) := by rw [pow_succ]
              _ ≤ (858 / 1000 : ℝ) ^ 600 * 1 := by gcongr; norm_num
              _ = (858 / 1000 : ℝ) ^ 600 := by ring
          have hcomb : (2719 / 1000 : ℝ) ^ 80 * (858 / 1000 : ℝ) ^ 600 ≤ (23 / 100 : ℝ) ^ 8 := by
            have h1 : (2719 / 1000 : ℝ) ^ 10 ≤ 22100 := by norm_num
            have h2 : (858 / 1000 : ℝ) ^ 75 ≤ 104 / 10000000 := by
              have h15 : (858 / 1000 : ℝ) ^ 15 ≤ 1006 / 10000 := by norm_num
              calc (858 / 1000 : ℝ) ^ 75 = ((858 / 1000 : ℝ) ^ 15) ^ 5 := by rw [← pow_mul]
                _ ≤ (1006 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h15 5
                _ ≤ 104 / 10000000 := by norm_num
            calc (2719 / 1000 : ℝ) ^ 80 * (858 / 1000 : ℝ) ^ 600
                = ((2719 / 1000 : ℝ) ^ 10) ^ 8 * ((858 / 1000 : ℝ) ^ 75) ^ 8 := by rw [← pow_mul, ← pow_mul]
              _ = ((2719 / 1000 : ℝ) ^ 10 * (858 / 1000 : ℝ) ^ 75) ^ 8 := by rw [← mul_pow]
              _ ≤ (22100 * (104 / 10000000 : ℝ)) ^ 8 := by gcongr
              _ ≤ (23 / 100 : ℝ) ^ 8 := by gcongr; norm_num
          have hfac : (520 * (1 - ρ)⁻¹ + 1 / (1 - ρ) ^ 2) ≤ 4000 := by norm_num [ρ, w]
          calc (520 : ℝ) * (Real.exp 80 * ρ ^ 601) * (1 - ρ)⁻¹ + (Real.exp 80 * ρ ^ 601) * (1 / (1 - ρ) ^ 2)
              = (Real.exp 80 * ρ ^ 601) * (520 * (1 - ρ)⁻¹ + 1 / (1 - ρ) ^ 2) := by ring
            _ ≤ ((2719 / 1000 : ℝ) ^ 80 * (858 / 1000 : ℝ) ^ 600) * 4000 := by
                gcongr
            _ ≤ (23 / 100 : ℝ) ^ 8 * 4000 := by gcongr
            _ ≤ 4 / 100 := by norm_num
  have hcomb_all : ∑ i ∈ range 520, ((i : ℝ) + 1) * (q (81 + i) : ℝ) * w ^ (81 + i) +
      ∑' i : ℕ, (((i + 520 : ℕ) : ℝ) + 1) * (q (81 + (i + 520)) : ℝ) * w ^ (81 + (i + 520)) ≤ 6 / 100 := by
    linarith [hpart1, hpart2]
  exact le_trans hstep1 hcomb_all

end TailBound


open PowerSeries Finset

section Step4

def smallPrimes100 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
def primes5_601 : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 983, 1013, 1019, 1031, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1217, 1223, 1229, 1259, 1277, 1283, 1289, 1301, 1307, 1319, 1361, 1367, 1373, 1409, 1427, 1433, 1439, 1451, 1481, 1487, 1493, 1499, 1511, 1523, 1553, 1559, 1571, 1583, 1601, 1607, 1613, 1619, 1637, 1667, 1697, 1709, 1721, 1733, 1787, 1811, 1823, 1847, 1871, 1877, 1889, 1901, 1907, 1913, 1931, 1949, 1973, 1979, 1997, 2003, 2027, 2039, 2063, 2069, 2081, 2087, 2099, 2111, 2129, 2141, 2153, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2333, 2339, 2351, 2357, 2381, 2393, 2399, 2411, 2417, 2423, 2441, 2447, 2459, 2477, 2531, 2543, 2549, 2579, 2591, 2609, 2621, 2633, 2657, 2663, 2687, 2693, 2699, 2711, 2729, 2741, 2753, 2777, 2789, 2801, 2819, 2837, 2843, 2861, 2879, 2897, 2903, 2909, 2927, 2939, 2957, 2963, 2969, 2999, 3011, 3023, 3041, 3083, 3089, 3119, 3137, 3167, 3191, 3203, 3209, 3221, 3251, 3257, 3299, 3323, 3329, 3347, 3359, 3371, 3389, 3407, 3413, 3449, 3461, 3467, 3491, 3527, 3533, 3539, 3557, 3581, 3593, 3617, 3623, 3659, 3671, 3677, 3701, 3719, 3761, 3767, 3779, 3797, 3803, 3821, 3833, 3851, 3863, 3881, 3911, 3917, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4049, 4073, 4079, 4091, 4127, 4133, 4139, 4157, 4211, 4217, 4229, 4241, 4253, 4259, 4271, 4283, 4289, 4337, 4349, 4373, 4391, 4397, 4409, 4421, 4451, 4457, 4463, 4481, 4493, 4517, 4523, 4547, 4583, 4637, 4643, 4649, 4673, 4679, 4691, 4703, 4721, 4733, 4751, 4787, 4793, 4799, 4817, 4871, 4877, 4889, 4919, 4931, 4937, 4943, 4967, 4973, 5003, 5009, 5021, 5039, 5051, 5081, 5087, 5099, 5147, 5153, 5171, 5189, 5231, 5237, 5261, 5273, 5279, 5297, 5303, 5309, 5333, 5351, 5381, 5387, 5393, 5399, 5417, 5441, 5471, 5477, 5483, 5501, 5507, 5519, 5531, 5573, 5591, 5639, 5651, 5657, 5669, 5693, 5711, 5717, 5741, 5783, 5801, 5807, 5813, 5843, 5849, 5861, 5867, 5879, 5897, 5903, 5927, 5939, 5981, 5987, 6011, 6029, 6047, 6053, 6089, 6101, 6113, 6131, 6143, 6173, 6197, 6203, 6221, 6257, 6263, 6269, 6287, 6299, 6311, 6317, 6323, 6329, 6353, 6359, 6389, 6449, 6473, 6491, 6521, 6551, 6563, 6569, 6581, 6599, 6653, 6659, 6689, 6701, 6719, 6737, 6761, 6779, 6791, 6803, 6827, 6833, 6857, 6863, 6869, 6899, 6911, 6917, 6947, 6959, 6971, 6977, 6983, 7001, 7013, 7019, 7043, 7079, 7103, 7109, 7121, 7127, 7151, 7187, 7193, 7211, 7229, 7247, 7253, 7283, 7307, 7331, 7349, 7433, 7451, 7457, 7481, 7487, 7499, 7517, 7523, 7529, 7541, 7547, 7559, 7577, 7583, 7589, 7607, 7643, 7649, 7673, 7691, 7703, 7727, 7757, 7793, 7817, 7823, 7829, 7841, 7853, 7877, 7883, 7901, 7907, 7919, 7937, 7949, 8009, 8039, 8069, 8081, 8087, 8093, 8111, 8117, 8123, 8147, 8171, 8219, 8231, 8237, 8243, 8273, 8291, 8297, 8363, 8369, 8387, 8423, 8429, 8447, 8501, 8513, 8537, 8543, 8573, 8597, 8609, 8627, 8663, 8669, 8681, 8693, 8699, 8741, 8747, 8753, 8783, 8807, 8819, 8831, 8837, 8849, 8861, 8867, 8933, 8951, 8963, 8969, 8999, 9011, 9029, 9041, 9059, 9137, 9161, 9173, 9203, 9209, 9221, 9227, 9239, 9257, 9281, 9293, 9311, 9323, 9341, 9371, 9377, 9413, 9419, 9431, 9437, 9461, 9467, 9473, 9479, 9491, 9497, 9521, 9533, 9539, 9551, 9587, 9623, 9629, 9677]
def q80 : Array ℕ := #[5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887, 911, 929]
def A41_num : Array ℤ := #[200, 155, -168, -157, -25, 78, 141, 5, -118, -47, 42, 39, -7, -62, -33, 69, 77, -17, -85, -69, 27, 97, 43, -46, -60, -11, 42, 35, -22, -37, 6, 40, 23, -27, -51, -11, 43, 44, -3, -41, -30]

def isPrimeLt10000 (p : ℕ) : Bool :=
  2 ≤ p && p < 10000 && smallPrimes100.all (fun d => p ≤ d || p % d != 0)

lemma prime_of_isPrimeLt10000 {p : ℕ} (h : isPrimeLt10000 p = true) : p.Prime := by
  simp only [isPrimeLt10000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hp2, hp10000⟩, hall⟩
  by_contra hnp
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt100 : p.minFac < 100 := by nlinarith
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : p.minFac ∈ smallPrimes100 := by
    have hcheck : ∀ d < 100, d.Prime → d ∈ smallPrimes100 := by decide
    exact hcheck p.minFac hlt100 hmf_prime
  have hdiv : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  have hlt_p : p.minFac < p := by nlinarith [hmf_prime.two_le]
  rcases hall p.minFac hmem with hle | hne
  · omega
  · exact hne hdiv

lemma isPrimeLt10000_of_prime {p : ℕ} (hp : p.Prime) (hlt : p < 10000) :
    isPrimeLt10000 p = true := by
  simp only [isPrimeLt10000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨hp.two_le, hlt⟩, fun d hd => ?_⟩
  by_cases hle : p ≤ d
  · exact Or.inl hle
  · right
    have hd_prime : d.Prime := by
      have hcheck : ∀ x ∈ smallPrimes100, x.Prime := by decide
      exact hcheck d hd
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
    · exact hd_prime.ne_one h1
    · omega

def listStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => (a < b) && listStrictlySorted (b :: t)

lemma pairwise_lt_of_listStrictlySorted : ∀ l : List ℕ, listStrictlySorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [listStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_listStrictlySorted (b :: t) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ih⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (ih.1 x hxt)

lemma q600_le_10000 (_hinf : (Set.ofPred (fun p => p.Prime ∧ p % 6 = 5)).Infinite) :
    Nat.nth (fun p => p.Prime ∧ p % 6 = 5) 600 ≤ 10000 := by
  have hlen : primes5_601.length = 601 := by decide +kernel
  have hsort : listStrictlySorted primes5_601 = true := by decide +kernel
  have hall : primes5_601.all (fun p => isPrimeLt10000 p && (p % 6 == 5)) = true := by decide +kernel
  have hpw := pairwise_lt_of_listStrictlySorted primes5_601 hsort
  have hnodup : primes5_601.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hsub : primes5_601.toFinset ⊆ (range 10000).filter (fun p => p.Prime ∧ p % 6 = 5) := by
    intro p hp
    rw [List.mem_toFinset] at hp
    rw [List.all_eq_true] at hall
    have h1 := hall p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hlt : p < 10000 := by
      have := h1.1
      simp only [isPrimeLt10000, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.2
    simp only [mem_filter, mem_range]
    exact ⟨hlt, prime_of_isPrimeLt10000 h1.1, h1.2⟩
  have hcard : 601 ≤ ((range 10000).filter (fun p => p.Prime ∧ p % 6 = 5)).card := by
    calc 601 = primes5_601.length := hlen.symm
      _ = primes5_601.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ ((range 10000).filter (fun p => p.Prime ∧ p % 6 = 5)).card := card_le_card hsub
  have hcount : 601 ≤ Nat.count (fun p => p.Prime ∧ p % 6 = 5) 10000 := by
    rw [Nat.count_eq_card_filter_range]; exact hcard
  have hlt : Nat.nth (fun p => p.Prime ∧ p % 6 = 5) 600 < 10000 :=
    (Nat.nth_lt_of_lt_count (by omega : 600 < Nat.count (fun p => p.Prime ∧ p % 6 = 5) 10000))
  omega

lemma q_eq_q80 (_hinf : (Set.ofPred (fun p => p.Prime ∧ p % 6 = 5)).Infinite) :
    ∀ i < 80, Nat.nth (fun p => p.Prime ∧ p % 6 = 5) i = q80.getD i 0 := by
  have hfilt : (List.range 930).filter (fun p => isPrimeLt10000 p && (p % 6 == 5)) = q80.toList := by
    decide +kernel
  have hlen : q80.toList.length = 80 := by decide +kernel
  have hsort : listStrictlySorted q80.toList = true := by decide +kernel
  have hpw := pairwise_lt_of_listStrictlySorted q80.toList hsort
  intro i hi
  have hgetD : q80.getD i 0 = q80.toList[i]'(by omega) := by
    simp [Array.getD, show i < q80.size by rw [← Array.length_toList]; omega]
  rw [hgetD]
  set p := q80.toList[i]'(by omega)
  have hp_mem : p ∈ (List.range 930).filter (fun p => isPrimeLt10000 p && (p % 6 == 5)) := by
    rw [hfilt]; exact List.getElem_mem _
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hp_mem
  have hp_pred : p.Prime ∧ p % 6 = 5 := ⟨prime_of_isPrimeLt10000 hp_mem.2.1, hp_mem.2.2⟩
  have hcount_p : Nat.count (fun x => x.Prime ∧ x % 6 = 5) p = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (range p).filter (fun x => x.Prime ∧ x % 6 = 5) =
        (q80.toList.take i).toFinset := by
      ext x
      simp only [mem_filter, mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hxp, hx_pr, hx_mod⟩
        have hx_mem : x ∈ q80.toList := by
          rw [← hfilt, List.mem_filter, List.mem_range]
          exact ⟨by omega, by simp [isPrimeLt10000_of_prime hx_pr (by omega), hx_mod]⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx_mem
        have hji : j < i := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hij
          · omega
          · have := List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij
            omega
        exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
      · intro hx
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
        have hjlt : j < q80.toList.length := by omega
        have hji : j < i := by omega
        have hx_lt : q80.toList[j]'hjlt < p :=
          List.pairwise_iff_getElem.mp hpw j i hjlt (by omega) hji
        have hx_in : q80.toList[j]'hjlt ∈ (List.range 930).filter (fun p => isPrimeLt10000 p && (p % 6 == 5)) := by
          rw [hfilt]; exact List.getElem_mem _
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hx_in
        exact ⟨hx_lt, prime_of_isPrimeLt10000 hx_in.2.1, hx_in.2.2⟩
    rw [hset, List.toFinset_card_of_nodup ((hpw.imp (fun h => ne_of_lt h)).take)]
    simp [hlen, show i ≤ 80 by omega]
  rw [← hcount_p, Nat.nth_count hp_pred]

end Step4


section FinalGlue

open PowerSeries Finset

def w0Q : ℚ := -40301 / 50000

def D0Q (n : ℕ) : ℚ :=
  if n < 80 then
    (List.range (n + 1)).foldl (fun acc k => acc + (q80.getD k 0 : ℚ) * w0Q ^ k) 0
  else 0

def AQ (n : ℕ) : ℚ :=
  if n < 41 then (A41_num.getD n 0 : ℚ) / 1000 else 0

def E0Q (n : ℕ) : ℚ :=
  (if n == 0 then 1 else 0) -
    (List.range (n + 1)).foldl (fun acc k => acc + D0Q k * AQ (n - k)) 0

def normE0Q : ℚ :=
  (List.range 120).foldl (fun acc n => acc + |E0Q n|) 0

def dD0Q (n : ℕ) : ℚ :=
  (List.range n).foldl (fun acc j => acc + (q80.getD (j + 1) 0 : ℚ) * ((j + 1 : ℕ) : ℚ) * w0Q ^ j) 0

def normdD0Q : ℚ :=
  (List.range 80).foldl (fun acc n => acc + |dD0Q n|) 0

def normAQ : ℚ :=
  (List.range 41).foldl (fun acc n => acc + |AQ n|) 0

lemma normE0Q_le : normE0Q ≤ 79 / 100 := by decide +kernel
lemma normdD0Q_le : normdD0Q ≤ 1750 := by decide +kernel
lemma normAQ_le : normAQ ≤ 2333 / 1000 := by decide +kernel

lemma foldl_add_eq_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, sum_range_succ]

lemma abs_pow_sub_pow_le' {x y c : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ c) (hy : |y| ≤ c) (k : ℕ) :
    |x ^ k - y ^ k| ≤ |x - y| * (k : ℝ) * c ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hdecomp : x ^ (m + 2) - y ^ (m + 2) = (x - y) * x ^ (m + 1) + y * (x ^ (m + 1) - y ^ (m + 1)) := by ring
      rw [hdecomp]
      calc |(x - y) * x ^ (m + 1) + y * (x ^ (m + 1) - y ^ (m + 1))|
          ≤ |(x - y) * x ^ (m + 1)| + |y * (x ^ (m + 1) - y ^ (m + 1))| := abs_add_le _ _
        _ = |x - y| * |x| ^ (m + 1) + |y| * |x ^ (m + 1) - y ^ (m + 1)| := by rw [abs_mul, abs_pow, abs_mul]
        _ ≤ |x - y| * c ^ (m + 1) + c * (|x - y| * ((m + 1 : ℕ) : ℝ) * c ^ m) := by
            gcongr; simpa using ih
        _ = |x - y| * ((m + 2 : ℕ) : ℝ) * c ^ (m + 1) := by
            push_cast; rw [pow_succ]; ring

lemma taylor_pow_bound {w w₀ : ℝ} (hw : |w| ≤ 81 / 100) (hw₀ : |w₀| ≤ 81 / 100) (k : ℕ) :
    |w ^ k - w₀ ^ k - (w - w₀) * (k : ℝ) * w₀ ^ (k - 1)| ≤
      (w - w₀) ^ 2 * (k : ℝ) ^ 2 * (81 / 100 : ℝ) ^ (k - 2) := by
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp; positivity
    | succ m =>
      have hgeom : w ^ (m + 2) - w₀ ^ (m + 2) = (w - w₀) * ∑ j ∈ range (m + 2), w ^ j * w₀ ^ (m + 1 - j) := by
        rw [mul_sum]
        have htele : ∀ n, ∑ j ∈ range (n + 1), (w - w₀) * (w ^ j * w₀ ^ (n - j)) = w ^ (n + 1) - w₀ ^ (n + 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
            have hshift : ∑ j ∈ range (n + 1), (w - w₀) * (w ^ j * w₀ ^ (n + 1 - j)) =
                w₀ * ∑ j ∈ range (n + 1), (w - w₀) * (w ^ j * w₀ ^ (n - j)) := by
              rw [mul_sum]
              refine sum_congr rfl (fun j hj => ?_)
              simp only [mem_range] at hj
              rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring
            rw [hshift, ih]; ring
        exact (htele (m + 1)).symm
      have hlin : (w - w₀) * ((m + 2 : ℕ) : ℝ) * w₀ ^ (m + 1) =
          (w - w₀) * ∑ j ∈ range (m + 2), w₀ ^ j * w₀ ^ (m + 1 - j) := by
        have hconst : ∀ j ∈ range (m + 2), w₀ ^ j * w₀ ^ (m + 1 - j) = w₀ ^ (m + 1) := by
          intro j hj; simp only [mem_range] at hj
          rw [← pow_add, show j + (m + 1 - j) = m + 1 by omega]
        rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul]; ring
      simp only [show m + 1 + 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [hgeom, hlin, ← mul_sub, ← sum_sub_distrib, abs_mul]
      calc |w - w₀| * |∑ j ∈ range (m + 2), (w ^ j * w₀ ^ (m + 1 - j) - w₀ ^ j * w₀ ^ (m + 1 - j))|
          ≤ |w - w₀| * ∑ j ∈ range (m + 2), |(w ^ j - w₀ ^ j) * w₀ ^ (m + 1 - j)| := by
            gcongr
            calc |∑ j ∈ range (m + 2), (w ^ j * w₀ ^ (m + 1 - j) - w₀ ^ j * w₀ ^ (m + 1 - j))|
                ≤ ∑ j ∈ range (m + 2), |w ^ j * w₀ ^ (m + 1 - j) - w₀ ^ j * w₀ ^ (m + 1 - j)| :=
                  abs_sum_le_sum_abs _ _
              _ = ∑ j ∈ range (m + 2), |(w ^ j - w₀ ^ j) * w₀ ^ (m + 1 - j)| := by
                  refine sum_congr rfl (fun j _ => by ring_nf)
        _ ≤ |w - w₀| * ∑ j ∈ range (m + 2), (|w - w₀| * ((m + 2 : ℕ) : ℝ) * (81 / 100 : ℝ) ^ m) := by
            gcongr with j hj
            simp only [mem_range] at hj
            rw [abs_mul, abs_pow]
            cases j with
            | zero => simp; positivity
            | succ j' =>
              calc |w ^ (j' + 1) - w₀ ^ (j' + 1)| * |w₀| ^ (m + 1 - (j' + 1))
                  ≤ (|w - w₀| * ((j' + 1 : ℕ) : ℝ) * (81 / 100 : ℝ) ^ j') * (81 / 100 : ℝ) ^ (m - j') := by
                    have h1 := abs_pow_sub_pow_le' (by norm_num : (0 : ℝ) ≤ 81 / 100) hw hw₀ (j' + 1)
                    simp only [Nat.add_sub_cancel] at h1
                    have h2 : |w₀| ^ (m + 1 - (j' + 1)) ≤ (81 / 100 : ℝ) ^ (m - j') := by
                      rw [show m + 1 - (j' + 1) = m - j' by omega]
                      exact pow_le_pow_left₀ (abs_nonneg _) hw₀ _
                    gcongr
                _ = |w - w₀| * ((j' + 1 : ℕ) : ℝ) * (81 / 100 : ℝ) ^ m := by
                    rw [mul_assoc, ← pow_add, show j' + (m - j') = m by omega]
                _ ≤ |w - w₀| * ((m + 2 : ℕ) : ℝ) * (81 / 100 : ℝ) ^ m := by
                    gcongr
        _ = (w - w₀) ^ 2 * ((m + 2 : ℕ) : ℝ) ^ 2 * (81 / 100 : ℝ) ^ m := by
            rw [sum_const, card_range, nsmul_eq_mul, ← sq_abs (w - w₀)]; ring

theorem prove_H2 :
    let P : PowerSeries ℚ := PowerSeries.mk fun n => (Nat.nth (fun p => p.Prime ∧ p % 6 = 5) n : ℚ)
    ∀ L : ℝ, -1.24067 < L → L ≤ -1.24066 → ∀ D : PowerSeries ℝ,
      (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) →
      Summable (fun n => ‖coeff n D‖) →
      ∃ U : PowerSeries ℝ, D * U = 1 ∧ Summable (fun n => ‖coeff n U‖) := by
  intro P L hL1 hL2 D hfactor hD
  set q : ℕ → ℕ := Nat.nth (fun p => p.Prime ∧ p % 6 = 5)
  have hq_mono : Monotone q := (Nat.nth_strictMono primes5_infinite).monotone
  have hq600 : q 600 ≤ 10000 := q600_le_10000 primes5_infinite
  have hq80 : ∀ i < 80, q i = q80.getD i 0 := q_eq_q80 primes5_infinite
  let A : PowerSeries ℝ := PowerSeries.mk (fun n => (AQ n : ℝ))
  let D₀ : PowerSeries ℝ := PowerSeries.mk (fun n => (D0Q n : ℝ))
  let D_head : PowerSeries ℝ := PowerSeries.mk (fun n => if n < 80 then coeff n D else 0)
  let D_tail : PowerSeries ℝ := PowerSeries.mk (fun n => if n < 80 then 0 else coeff n D)
  have hD_split : D = D₀ + (D_head - D₀) + D_tail := by
    ext n
    simp only [map_add, map_sub, D_head, D_tail, coeff_mk]
    split_ifs <;> ring
  have hA_summ : Summable (fun n => ‖coeff n A‖) := by
    refine summable_of_ne_finset_zero (s := range 41) (fun n hn => ?_)
    simp only [mem_range, not_lt] at hn
    simp [A, AQ, show ¬ n < 41 by omega]
  have hA_norm : ∑' n, ‖coeff n A‖ ≤ 2333 / 1000 := by
    rw [tsum_eq_sum (s := range 41) (fun n hn => by
      simp only [mem_range, not_lt] at hn; simp [A, AQ, show ¬ n < 41 by omega])]
    have heq : ∑ n ∈ range 41, ‖coeff n A‖ = (normAQ : ℝ) := by
      simp only [A, coeff_mk, Real.norm_eq_abs, normAQ, foldl_add_eq_sum]
      push_cast; rfl
    rw [heq]
    have hle : (normAQ : ℝ) ≤ ((2333 / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr normAQ_le
    simpa using hle
  have hE0_summ : Summable (fun n => ‖coeff n (1 - D₀ * A)‖) := by
    refine summable_of_ne_finset_zero (s := range 120) (fun n hn => ?_)
    simp only [mem_range, not_lt] at hn
    rw [map_sub, coeff_one, if_neg (by omega), zero_sub, norm_neg, coeff_mul]
    have hzero : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 D₀ * coeff p.2 A = 0 := by
      refine sum_eq_zero (fun p hp => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 < 80
      · have h2 : ¬ p.2 < 41 := by omega
        simp [A, AQ, h2]
      · simp [D₀, D0Q, h1]
    rw [hzero, norm_zero]
  have hE0_norm : ∑' n, ‖coeff n (1 - D₀ * A)‖ ≤ 79 / 100 := by
    rw [tsum_eq_sum (s := range 120) (fun n hn => by
      simp only [mem_range, not_lt] at hn
      rw [map_sub, coeff_one, if_neg (by omega), zero_sub, norm_neg, coeff_mul]
      have hzero : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 D₀ * coeff p.2 A = 0 := by
        refine sum_eq_zero (fun p hp => ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases h1 : p.1 < 80
        · simp [A, AQ, show ¬ p.2 < 41 by omega]
        · simp [D₀, D0Q, h1]
      rw [hzero, norm_zero])]
    have hcoeff_E0 : ∀ n, coeff n (1 - D₀ * A) = (E0Q n : ℝ) := by
      intro n
      rw [map_sub, coeff_one, coeff_mul, E0Q, foldl_add_eq_sum]
      have hanti : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 D₀ * coeff p.2 A =
          ∑ k ∈ range (n + 1), (D0Q k : ℝ) * (AQ (n - k) : ℝ) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a D₀ * coeff b A)]
        simp [D₀, A]
      rw [hanti]
      by_cases hn0 : n = 0 <;> simp [hn0]
    have heq : ∑ n ∈ range 120, ‖coeff n (1 - D₀ * A)‖ = (normE0Q : ℝ) := by
      simp_rw [hcoeff_E0, Real.norm_eq_abs]
      rw [normE0Q, foldl_add_eq_sum]
      push_cast; rfl
    rw [heq]
    have hle : (normE0Q : ℝ) ≤ ((79 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr normE0Q_le
    simpa using hle
  -- Bound ‖D_head - D₀‖_1 ≤ 13 / 1000
  have hD_head_coeff : ∀ n < 80, coeff n D = ∑ k ∈ range (n + 1), (q k : ℝ) * (L⁻¹) ^ k := by
    intro n _
    induction n with
    | zero =>
      have h := congrArg (coeff 0) hfactor
      simp only [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_rescale, pow_zero,
        one_mul, coeff_map, P, coeff_mk] at h
      simpa [q] using h
    | succ n ih =>
      have h := congrArg (coeff (n + 1)) hfactor
      simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_rescale, coeff_map, P, coeff_mk] at h
      rw [sum_range_succ, ← ih (by omega)]
      simp only [Rat.coe_castHom, Rat.cast_natCast] at h
      linarith
  have hDiff_summ : Summable (fun n => ‖coeff n (D_head - D₀)‖) := by
    refine summable_of_ne_finset_zero (s := range 80) (fun n hn => ?_)
    simp only [mem_range, not_lt] at hn
    simp [D_head, D₀, D0Q, show ¬ n < 80 by omega]
  have hDiff_norm : ∑' n, ‖coeff n (D_head - D₀)‖ ≤ 13 / 1000 := by
    rw [tsum_eq_sum (s := range 80) (fun n hn => by
      simp only [mem_range, not_lt] at hn; simp [D_head, D₀, D0Q, show ¬ n < 80 by omega])]
    set w : ℝ := L⁻¹
    set w₀ : ℝ := (w0Q : ℝ)
    have hw_abs : |w| ≤ 81 / 100 := by
      rw [abs_inv, abs_of_neg (by linarith)]
      have : (1.24066 : ℝ)⁻¹ ≤ 81 / 100 := by norm_num
      exact le_trans (inv_anti₀ (by norm_num) (by linarith)) this
    have hw₀_abs : |w₀| ≤ 81 / 100 := by norm_num [w₀, w0Q]
    have hww₀ : |w - w₀| ≤ 4 / 1000000 := by
      have h1 : -1 / 1.24066 ≤ w := by
        rw [neg_div, show w = L⁻¹ from rfl]
        have hpos : (0 : ℝ) < -L := by linarith
        have hle : (1.24066 : ℝ) ≤ -L := by linarith
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1.24066) hle
        rw [inv_neg] at hinv
        linarith
      have h2 : w < -1 / 1.24067 := by
        rw [neg_div, show w = L⁻¹ from rfl]
        have hlt : -L < 1.24067 := by linarith
        have hinv := inv_strictAnti₀ (by linarith : (0 : ℝ) < -L) hlt
        rw [inv_neg] at hinv
        linarith
      rw [abs_le]
      norm_num [w₀, w0Q] at h1 h2 ⊢
      constructor <;> linarith
    have hterm_n : ∀ n ∈ range 80, ‖coeff n (D_head - D₀)‖ ≤
        |w - w₀| * |(dD0Q n : ℝ)| + (w - w₀) ^ 2 * (160000 * (1 / (1 - 81 / 100 : ℝ) ^ 2)) := by
      intro n hn
      simp only [mem_range] at hn
      rw [map_sub]
      dsimp only [D_head, D₀]
      rw [coeff_mk, coeff_mk, if_pos hn, hD_head_coeff n hn, D0Q, if_pos hn,
        foldl_add_eq_sum]
      push_cast
      rw [← sum_sub_distrib]
      have hq_eq_sum : ∑ k ∈ range (n + 1), ((q k : ℝ) * w ^ k - (q80.getD k 0 : ℝ) * w₀ ^ k) =
          (w - w₀) * (dD0Q n : ℝ) +
          ∑ k ∈ range (n + 1), (q k : ℝ) * (w ^ k - w₀ ^ k - (w - w₀) * (k : ℝ) * w₀ ^ (k - 1)) := by
        have hdD : (dD0Q n : ℝ) = ∑ k ∈ range (n + 1), (q k : ℝ) * (k : ℝ) * w₀ ^ (k - 1) := by
          rw [dD0Q, foldl_add_eq_sum]
          push_cast
          rw [sum_range_succ']
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
          refine sum_congr rfl (fun j hj => ?_)
          simp only [mem_range] at hj
          rw [hq80 (j + 1) (by omega), Nat.add_sub_cancel]
          push_cast; ring
        rw [hdD, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl (fun k hk => ?_)
        simp only [mem_range] at hk
        rw [hq80 k (by omega)]
        ring
      rw [Real.norm_eq_abs, hq_eq_sum]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul]
      gcongr
      calc |∑ k ∈ range (n + 1), (q k : ℝ) * (w ^ k - w₀ ^ k - (w - w₀) * (k : ℝ) * w₀ ^ (k - 1))|
          ≤ ∑ k ∈ range (n + 1), |(q k : ℝ) * (w ^ k - w₀ ^ k - (w - w₀) * (k : ℝ) * w₀ ^ (k - 1))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range (n + 1), (q k : ℝ) * ((w - w₀) ^ 2 * (k : ℝ) ^ 2 * (81 / 100 : ℝ) ^ (k - 2)) := by
            refine sum_le_sum (fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            gcongr; exact taylor_pow_bound hw_abs hw₀_abs k
        _ ≤ (w - w₀) ^ 2 * (160000 * ∑ k ∈ range (n + 1), (((k : ℝ) + 1) * (81 / 100 : ℝ) ^ k)) := by
            rw [mul_sum, mul_sum]
            refine sum_le_sum (fun k hk => ?_)
            simp only [mem_range] at hk
            have hqk_le : (q k : ℝ) ≤ 1000 := by
              rw [hq80 k (by omega)]
              have hle1000 : q80.toList.all (fun p => p ≤ 1000) = true := by decide +kernel
              have hsz : q80.size = 80 := by decide +kernel
              have hgetD : q80.getD k 0 = q80.toList[k]'(by rw [Array.length_toList]; omega) := by
                simp [Array.getD, show k < q80.size by omega]
              rw [hgetD]
              have hmem : q80.toList[k]'(by rw [Array.length_toList]; omega) ∈ q80.toList :=
                List.getElem_mem _
              have := (List.all_eq_true.mp hle1000) _ hmem
              simp only [decide_eq_true_eq] at this
              exact_mod_cast this
            have hk_le : (k : ℝ) ≤ 80 := by exact_mod_cast (show k ≤ 80 by omega)
            have hk2 : (k : ℝ) ^ 2 ≤ 80 * ((k : ℝ) + 1) := by nlinarith
            have hpow_shift : (81 / 100 : ℝ) ^ (k - 2) ≤ 2 * (81 / 100 : ℝ) ^ k := by
              by_cases hk2' : 2 ≤ k
              · have : (81 / 100 : ℝ) ^ k = (81 / 100 : ℝ) ^ (k - 2) * (81 / 100 : ℝ) ^ 2 := by
                  rw [← pow_add, show k - 2 + 2 = k by omega]
                rw [this]
                have : (0 : ℝ) ≤ (81 / 100 : ℝ) ^ (k - 2) := by positivity
                nlinarith
              · interval_cases k <;> norm_num
            calc (q k : ℝ) * ((w - w₀) ^ 2 * (k : ℝ) ^ 2 * (81 / 100 : ℝ) ^ (k - 2))
                = (q k : ℝ) * (k : ℝ) ^ 2 * (w - w₀) ^ 2 * (81 / 100 : ℝ) ^ (k - 2) := by ring
              _ ≤ 1000 * (80 * ((k : ℝ) + 1)) * (w - w₀) ^ 2 * (2 * (81 / 100 : ℝ) ^ k) := by
                  gcongr
              _ = (w - w₀) ^ 2 * (160000 * (((k : ℝ) + 1) * (81 / 100 : ℝ) ^ k)) := by ring
        _ ≤ (w - w₀) ^ 2 * (160000 * (1 / (1 - 81 / 100 : ℝ) ^ 2)) := by
            have hgeom := summable_and_tsum_succ_mul_pow (by norm_num : (0 : ℝ) ≤ 81 / 100) (by norm_num)
            have hsum_le : ∑ k ∈ range (n + 1), (((k : ℝ) + 1) * (81 / 100 : ℝ) ^ k) ≤ 1 / (1 - 81 / 100 : ℝ) ^ 2 := by
              rw [← hgeom.2]
              exact hgeom.1.sum_le_tsum (range (n + 1)) (fun _ _ => by positivity)
            gcongr
    calc ∑ n ∈ range 80, ‖coeff n (D_head - D₀)‖
        ≤ ∑ n ∈ range 80, (|w - w₀| * |(dD0Q n : ℝ)| + (w - w₀) ^ 2 * (160000 * (1 / (1 - 81 / 100 : ℝ) ^ 2))) :=
          sum_le_sum hterm_n
      _ = |w - w₀| * (normdD0Q : ℝ) + 80 * ((w - w₀) ^ 2 * (160000 * (1 / (1 - 81 / 100 : ℝ) ^ 2))) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
          congr 2
          rw [normdD0Q, foldl_add_eq_sum]; push_cast; rfl
      _ ≤ (4 / 1000000 : ℝ) * 1750 + 80 * ((4 / 1000000 : ℝ) ^ 2 * (160000 * (1 / (1 - 81 / 100 : ℝ) ^ 2))) := by
          have hdD_le : (normdD0Q : ℝ) ≤ 1750 := by exact_mod_cast normdD0Q_le
          have hdD_nn : (0 : ℝ) ≤ (normdD0Q : ℝ) := by
            rw [normdD0Q, foldl_add_eq_sum]; push_cast; exact sum_nonneg (fun _ _ => abs_nonneg _)
          have hsq : (w - w₀) ^ 2 ≤ (4 / 1000000 : ℝ) ^ 2 := by
            rw [← sq_abs (w - w₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hww₀ 2
          gcongr
      _ ≤ 13 / 1000 := by norm_num
  have hTail_summ : Summable (fun n => ‖coeff n D_tail‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hD
    simp only [D_tail, coeff_mk]
    split_ifs <;> simp
  have hTail_norm : ∑' n, ‖coeff n D_tail‖ ≤ 6 / 100 := by
    have hsplit_t := hTail_summ.sum_add_tsum_nat_add 80
    have hzero : ∑ n ∈ range 80, ‖coeff n D_tail‖ = 0 := by
      refine sum_eq_zero (fun n hn => ?_)
      simp only [mem_range] at hn; simp [D_tail, hn]
    rw [← hsplit_t, hzero, zero_add]
    have hshift : (fun m => ‖coeff (m + 80) D_tail‖) = fun m => ‖coeff (80 + m) D‖ := by
      ext m; simp [D_tail, add_comm]
    rw [hshift]
    exact tsum_norm_coeff_D_tail_le hL1 hL2 hfactor hD hq_mono hq600 q_le_exp
  -- Combine all three parts via triangle inequality
  have h1DA : 1 - D * A = (1 - D₀ * A) - (D_head - D₀) * A - D_tail * A := by
    rw [hD_split]; ring
  have hDA_diff := summable_norm_coeff_mul hDiff_summ hA_summ
  have hDA_tail := summable_norm_coeff_mul hTail_summ hA_summ
  have h1DA_norm : ∑' n, ‖coeff n (1 - D * A)‖ < 1 := by
    rw [h1DA]
    have hle : ∀ n, ‖coeff n ((1 - D₀ * A) - (D_head - D₀) * A - D_tail * A)‖ ≤
        ‖coeff n (1 - D₀ * A)‖ + ‖coeff n ((D_head - D₀) * A)‖ + ‖coeff n (D_tail * A)‖ := by
      intro n
      rw [map_sub, map_sub]
      calc ‖coeff n (1 - D₀ * A) - coeff n ((D_head - D₀) * A) - coeff n (D_tail * A)‖
          ≤ ‖coeff n (1 - D₀ * A) - coeff n ((D_head - D₀) * A)‖ + ‖coeff n (D_tail * A)‖ := norm_sub_le _ _
        _ ≤ ‖coeff n (1 - D₀ * A)‖ + ‖coeff n ((D_head - D₀) * A)‖ + ‖coeff n (D_tail * A)‖ := by
            gcongr; exact norm_sub_le _ _
    have hsum_rhs : Summable (fun n => ‖coeff n (1 - D₀ * A)‖ + ‖coeff n ((D_head - D₀) * A)‖ + ‖coeff n (D_tail * A)‖) :=
      (hE0_summ.add hDA_diff.1).add hDA_tail.1
    have hsum_lhs : Summable (fun n => ‖coeff n ((1 - D₀ * A) - (D_head - D₀) * A - D_tail * A)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_rhs
    calc ∑' n, ‖coeff n ((1 - D₀ * A) - (D_head - D₀) * A - D_tail * A)‖
        ≤ ∑' n, (‖coeff n (1 - D₀ * A)‖ + ‖coeff n ((D_head - D₀) * A)‖ + ‖coeff n (D_tail * A)‖) :=
          hsum_lhs.tsum_le_tsum hle hsum_rhs
      _ = (∑' n, ‖coeff n (1 - D₀ * A)‖) + (∑' n, ‖coeff n ((D_head - D₀) * A)‖) + (∑' n, ‖coeff n (D_tail * A)‖) := by
          rw [(hE0_summ.add hDA_diff.1).tsum_add hDA_tail.1, hE0_summ.tsum_add hDA_diff.1]
      _ ≤ 79 / 100 + (13 / 1000) * (2333 / 1000) + (6 / 100) * (2333 / 1000) := by
          have h1 : ∑' n, ‖coeff n ((D_head - D₀) * A)‖ ≤ (13 / 1000) * (2333 / 1000) :=
            le_trans hDA_diff.2 (mul_le_mul hDiff_norm hA_norm (tsum_nonneg (fun _ => norm_nonneg _)) (by norm_num))
          have h2 : ∑' n, ‖coeff n (D_tail * A)‖ ≤ (6 / 100) * (2333 / 1000) :=
            le_trans hDA_tail.2 (mul_le_mul hTail_norm hA_norm (tsum_nonneg (fun _ => norm_nonneg _)) (by norm_num))
          linarith
      _ < 1 := by norm_num
  exact exists_l1_inv_of_approx hD hA_summ h1DA_norm

end FinalGlue

end H2Proof

theorem OMA.solution : OMA.R_oeis_a225130_R1.H2 := H2Proof.prove_H2
