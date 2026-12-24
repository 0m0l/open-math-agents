import OMAReductions.R_wp_are_there_infinitely_many_safe_and_sophie_germain_primes_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

-- Statement by @ihateSAS, correlation reduction by @zxcipo753 (#286417).
-- Each exceptional pair has a nonprime coordinate. Charge its von Mangoldt
-- weight to ψ - θ, using injectivity of the corresponding projection.
open Filter Topology Finset ArithmeticFunction
open OMA.S_wp_are_there_infinitely_many_safe_and_sophie_germain_primes

private lemma charge (s : Finset ℕ) (f g : ℕ → ℕ) (y : ℝ)
    (hf : Function.Injective f)
    (hs : ∀ n ∈ s, 0 < f n ∧ (f n : ℝ) ≤ y ∧ ¬ (f n).Prime ∧ 0 < g n ∧ (g n : ℝ) ≤ y)
    (hy : 1 ≤ y) :
    (∑ n ∈ s, vonMangoldt (f n) * vonMangoldt (g n)) ≤
      (Chebyshev.psi y - Chebyshev.theta y) * Real.log y := by
  calc
    _ ≤ ∑ n ∈ s, vonMangoldt (f n) * Real.log y := by
      refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      obtain ⟨_, _, _, hg, hgy⟩ := hs n hn
      exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hg) hgy)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_image hf.injOn, Chebyshev.psi_sub_theta_eq_sum_not_prime]
      refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => vonMangoldt_nonneg)) (Real.log_nonneg hy)
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      obtain ⟨h, h', hnp, _⟩ := hs n hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, Nat.le_floor h'⟩, hnp⟩

private lemma error_small (C ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      2 * Real.log (3 * (x : ℝ)) * (C * Real.sqrt (3 * (x : ℝ))) ≤ ε * (x : ℝ) := by
  have hlim : Tendsto (fun x : ℕ => 3 * (x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left (2 * C)
  apply eventually_atTop.1
  filter_upwards [hlim.eventually (hlog.def (show 0 < ε / 3 by positivity))] with x hx
  change ‖2 * C * Real.log (3 * (x : ℝ))‖ ≤ ε / 3 * ‖(3 * (x : ℝ)) ^ (1 / 2 : ℝ)‖ at hx
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hx
  calc
    _ = 2 * C * Real.log (3 * (x : ℝ)) * Real.sqrt (3 * (x : ℝ)) := by ring
    _ ≤ ε / 3 * Real.sqrt (3 * (x : ℝ)) * Real.sqrt (3 * (x : ℝ)) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (Real.sqrt_nonneg _)
    _ = ε * (x : ℝ) := by
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
        ring

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_safe_and_sophie_germain_primes_R2.H1 := by
  classical
  intro ε hε
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨X, hX⟩ := error_small C ε hε
  refine ⟨max 1 X, fun x hx => ?_⟩
  obtain ⟨hx1, hxX⟩ := max_le_iff.mp hx
  let y : ℝ := 3 * (x : ℝ)
  have hy : 1 ≤ y := by unfold y; exact_mod_cast (show 1 ≤ 3 * x by omega)
  let s := (Icc 1 x).filter fun n => ¬ IsSophieGermainPrime n
  have bounds (n : ℕ) (hn : n ∈ s) :
      0 < n ∧ (n : ℝ) ≤ y ∧ 0 < 2 * n + 1 ∧ ((2 * n + 1 : ℕ) : ℝ) ≤ y := by
    obtain ⟨hn1, hnx⟩ := mem_Icc.mp (mem_filter.mp hn).1
    unfold y
    exact ⟨hn1, by exact_mod_cast (show n ≤ 3 * x by omega), by omega,
      by exact_mod_cast (show 2 * n + 1 ≤ 3 * x by omega)⟩
  have h₁ := charge (s.filter Nat.Prime) (fun n => 2 * n + 1) id y
    (by intro a b h; dsimp at h; omega) (by
      intro n hn
      obtain ⟨hs, hp⟩ := mem_filter.mp hn
      obtain ⟨a,b,c,d⟩ := bounds n hs
      exact ⟨c,d,fun h => (mem_filter.mp hs).2 ⟨hp,h⟩,a,b⟩) hy
  have h₂ := charge (s.filter fun n => ¬ n.Prime) id (fun n => 2 * n + 1) y
    Function.injective_id (by
      intro n hn
      obtain ⟨hs, hp⟩ := mem_filter.mp hn
      obtain ⟨a,b,c,d⟩ := bounds n hs
      exact ⟨a,b,hp,c,d⟩) hy
  refine le_trans ?_ (hX x hxX)
  change (∑ n ∈ s, vonMangoldt n * vonMangoldt (2 * n + 1)) ≤
    2 * Real.log y * (C * Real.sqrt y)
  rw [← sum_filter_add_sum_filter_not s Nat.Prime]
  simp only [id_eq] at h₁ h₂
  have h₃ : (∑ n ∈ s with Nat.Prime n, vonMangoldt n * vonMangoldt (2 * n + 1)) ≤
      (Chebyshev.psi y - Chebyshev.theta y) * Real.log y := by
    apply le_trans _ h₁
    exact le_of_eq (sum_congr rfl fun n _ => mul_comm _ _)
  apply le_trans (add_le_add h₃ h₂)
  linarith [mul_le_mul_of_nonneg_right (hC y) (Real.log_nonneg hy)]
