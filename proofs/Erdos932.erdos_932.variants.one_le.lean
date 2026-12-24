import FormalConjectures.ErdosProblems.«932»
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Filter Finset Real

private abbrev p (n : ℕ) := n.nth Nat.Prime
private abbrev g (r : ℕ) := p (r + 1) - p r
private def exc (r : ℕ) := ∃ m, p r < m ∧ m < p (r + 1) ∧ m.maxPrimeFac < g r
private lemma pm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma lg (N B : ℕ) : (B : ℝ) * (#{r ∈ range N | B ≤ g r} : ℝ) ≤ p N := calc
  _ = ∑ _ ∈ {r ∈ range N | B ≤ g r}, (B : ℝ) := by simp [mul_comm]
  _ ≤ ∑ r ∈ {r ∈ range N | B ≤ g r}, (g r : ℝ) := sum_le_sum fun _ h => Nat.cast_le.2 (mem_filter.1 h).2
  _ ≤ ∑ r ∈ range N, (g r : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  _ = (p N : ℝ) - p 0 := by simp_rw [Nat.cast_sub (pm.monotone (Nat.le_succ _))]; exact sum_range_sub (fun i => (p i : ℝ)) N
  _ ≤ p N := sub_le_self _ (Nat.cast_nonneg _)

private lemma ec (N B : ℕ) : open scoped Classical in
    #{r ∈ range N | exc r} ≤ #{r ∈ range N | B ≤ g r} + #(Nat.smoothNumbersUpTo (p N) B) := by
  classical
  let E := {r ∈ range N | exc r}; let S := {r ∈ E | ¬ B ≤ g r}; let m r := if h : exc r then h.choose else 0
  have hd {r} (hr : r ∈ S) : r < N ∧ g r < B ∧ p r < m r ∧ m r < p (r + 1) ∧ (m r).maxPrimeFac < g r := by
    simp only [S, E, mem_filter, mem_range, not_le] at hr; exact ⟨hr.1.1, hr.2, by simpa [m, hr.1.2] using hr.1.2.choose_spec⟩
  exact (card_filter_add_card_filter_not (s := E) (B ≤ g ·)).symm.le.trans (add_le_add (card_le_card fun _ _ => by simp_all [E])
    (card_le_card_of_injOn m
      (fun r hr => by
        obtain ⟨_, _, _, hu, _⟩ := hd hr
        exact Nat.mem_smoothNumbersUpTo.2 ⟨hu.le.trans (pm.monotone (by omega)),
          Nat.mem_smoothNumbers'.2 fun q hq hdvd => lt_of_le_of_lt (Nat.le_maxPrimeFac (by omega) hq hdvd) (by omega)⟩)
      fun r hr s hs heq => by
        obtain ⟨_, _, _, _, _⟩ := hd hr; obtain ⟨_, _, _, _, _⟩ := hd hs
        rcases lt_trichotomy r s with h | h | h
        · have := pm.monotone (show r + 1 ≤ s by omega); omega
        · exact h
        · have := pm.monotone (show s + 1 ≤ r by omega); omega))

private lemma sp (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ e * n := by
  have hX : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp hX
  filter_upwards [hX.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)),
    hl.eventually_ge_atTop ((log 4 + 1) / e), hl.eventually_ge_atTop 1] with n hn h₁ h₂
  rw [Nat.floor_natCast] at hn; dsimp at h₁ h₂
  refine hn.trans ((div_le_iff₀ (by linarith)).2 ?_)
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).1 h₁) (Nat.cast_nonneg n)]

theorem OMA.solution : type_of% @Erdos932.erdos_932.variants.one_le := by
  classical
  have heq : { r : ℕ | 1 ≤ #{m ∈ Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |
      m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime} } = {r | exc r} := by
    ext r; change 0 < #{m ∈ Ioo (p r) (p (r + 1)) | m.maxPrimeFac < g r} ↔ exc r
    rw [card_pos]; simp [Finset.Nonempty, exc, and_assoc]
  rw [heq, Set.HasDensity, Metric.tendsto_nhds]; intro e he
  have Tl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp pm.tendsto_atTop)
  filter_upwards [(tendsto_nat_ceil_atTop.comp ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < 16 / e)).2 Tl)).eventually (sp (e / (8 * (16 + e))) (by positivity)),
    Tl.eventually_ge_atTop (8192 / e + 8), eventually_ge_atTop 2] with N hs hl hN
  dsimp at hs hl
  have hπ := Chebyshev.pi_ge (p N)
  rw [show Nat.primeCounting (p N) = N + 1 from Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N] at hπ
  have hx : (0 : ℝ) < p N := Nat.cast_pos.2 (Nat.prime_nth_prime N).pos
  set x := (p N : ℝ); set ℓ := log x; set B := ⌈16 / e * ℓ⌉₊
  have hS0 := Nat.smoothNumbersUpTo_card_le (p N) B; have hL := lg N B; have hE := ec N B
  have hℓ : 8 ≤ ℓ := by linarith [show 0 < 8192 / e by positivity]
  have hxe : exp ℓ = x := exp_log hx; have hel : 8192 ≤ e * ℓ := (div_le_iff₀' he).1 (by linarith)
  have hB : 16 * ℓ ≤ e * B := calc
    16 * ℓ = e * (16 / e * ℓ) := by field_simp
    _ ≤ e * B := by gcongr; exact Nat.le_ceil _
  have hk : (#B.primesBelow : ℝ) ≤ ℓ / 8 := by
    rw [Nat.primesBelow_card_eq_primeCounting']
    calc _ ≤ (Nat.primeCounting B : ℝ) := Nat.cast_le.2 (Nat.monotone_primeCounting' B.le_succ)
      _ ≤ e / (8 * (16 + e)) * (16 / e * ℓ + ℓ) := hs.trans (by gcongr; linarith [Nat.ceil_lt_add_one (show 0 ≤ 16 / e * ℓ by positivity)])
      _ = ℓ / 8 := by field_simp
  have h2 : (2 : ℝ) ^ #B.primesBelow ≤ exp (ℓ / 8) :=
    ((pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) _).trans_eq (by rw [← exp_nat_mul, mul_one])).trans (exp_le_exp.2 hk)
  have hq := quadratic_le_exp_of_nonneg (show 0 ≤ 3 * ℓ / 8 by linarith)
  have hS : 16 * ℓ * #(Nat.smoothNumbersUpTo (p N) B) ≤ e * x := calc
    _ ≤ e * exp (3 * ℓ / 8) * (exp (ℓ / 8) * exp (ℓ / 2)) := mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hq he.le])
      ((Nat.cast_le (α := ℝ).2 hS0).trans (by push_cast; exact mul_le_mul h2 (nat_sqrt_le_real_sqrt.trans_eq (by rw [exp_half, hxe])) (by positivity) (by positivity)))
      (by positivity) (by positivity)
    _ = e * x := by rw [← hxe, mul_assoc, ← exp_add, ← exp_add]; ring_nf
  rw [div_le_iff₀ (by linarith)] at hπ
  have hq2 := quadratic_le_exp_of_nonneg (show 0 ≤ ℓ by linarith); rw [hxe] at hq2
  have h2x := log_le_log (by positivity) (show x + 1 ≤ 2 * x by nlinarith); rw [log_mul two_ne_zero hx.ne'] at h2x
  have hxN : x ≤ 4 * ℓ * (N + 1) := by push_cast at hπ; nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le hx.le, log_two_lt_d9]
  have hcnt : (#{r ∈ range N | exc r} : ℝ) ≤ e * (N + 1) / 2 := by
    have := (Nat.cast_le (α := ℝ)).2 hE; push_cast at this
    refine le_of_mul_le_mul_left (?_ : 16 * ℓ * _ ≤ 16 * ℓ * _) (by linarith : (0 : ℝ) < 16 * ℓ)
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 16 * ℓ), mul_le_mul_of_nonneg_left hxN he.le,
      mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg #{r ∈ range N | B ≤ g r}), mul_le_mul_of_nonneg_left hL he.le]
  rw [dist_eq, sub_zero, Set.partialDensity, show (({r | exc r} ∩ Set.univ) ∩ Set.Iio N).ncard = #{r ∈ range N | exc r} by rw [← Set.ncard_coe_finset]; congr 1; ext; simp [and_comm],
    show (Set.univ ∩ Set.Iio N).ncard = N by rw [Set.univ_inter, show Set.Iio N = ((range N : Finset ℕ) : Set ℕ) by ext; simp]; simp, abs_of_nonneg (by positivity)]
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact (div_lt_iff₀ (by linarith)).2 (by nlinarith)

end
