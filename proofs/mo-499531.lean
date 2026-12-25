import OMAStatements.S_mo_499531
import Mathlib

namespace OMA_Helpers

lemma eq_zero_of_bdd (x B : ℝ) (hx : ∀ n : ℕ, (4 : ℝ) ^ n * |x| ≤ B) : x = 0 := by
  by_contra hne
  have hpos : 0 < |x| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / |x|) (by norm_num : (1 : ℝ) < 4)
  rw [div_lt_iff₀ hpos] at hn
  linarith [hx n]

lemma iter {A : Type} [AddCommGroup A] (f : A → ℝ) (hf : ∀ P, f (2 • P) = 4 * f P)
    (P : A) (n : ℕ) : f ((2 ^ n) • P) = 4 ^ n * f P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, hf, ih]; ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_499531.main := by
  intro A _ h C hC hh
  have hstep : ∀ (P : A) (n : ℕ),
      dist ((1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n * h ((2 ^ n) • P))
        ((1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 1) * h ((2 ^ (n + 1)) • P)) ≤ C / 12 * (4 : ℝ)⁻¹ ^ n := by
    intro P n
    have h1 := hh ((2 ^ n) • P)
    have hp : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n := by positivity
    rw [dist_comm, Real.dist_eq, pow_succ' 2 n, mul_smul]
    have e : (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 1) * h (2 • (2 ^ n) • P)
        - (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n * h ((2 ^ n) • P)
        = (1 / 12 * (4 : ℝ)⁻¹ ^ n) * (h (2 • (2 ^ n) • P) - 4 * h ((2 ^ n) • P)) := by
      rw [pow_succ]; ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (1 / 12 * (4 : ℝ)⁻¹ ^ n) * C := by gcongr
      _ = _ := by ring
  have hex : ∀ P : A, ∃ a : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n * h ((2 ^ n) • P)) Filter.atTop (nhds a) :=
    fun P ↦ cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ _ (by norm_num) (hstep P))
  choose g hg using hex
  have hb : ∀ P : A, |g P - (1 / 3 : ℝ) * h P| ≤ C / 9 := by
    intro P
    have h1 := dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) (hstep P) (hg P)
    rw [dist_comm, Real.dist_eq] at h1
    simp only [pow_zero, one_smul, mul_one] at h1
    refine h1.trans (le_of_eq ?_)
    norm_num
    ring
  have hd : ∀ P : A, g (2 • P) = 4 * g P := by
    intro P
    refine tendsto_nhds_unique (hg (2 • P)) ?_
    have h1 := ((hg P).comp (Filter.tendsto_add_atTop_nat 1)).const_mul 4
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp]
    rw [pow_succ 2 n, mul_smul, pow_succ]
    ring
  refine ⟨g, hg, hb, hd, ?_, ?_⟩
  · rintro P ⟨m, hm, hmP⟩
    refine eq_zero_of_bdd _ (∑ k ∈ Finset.range m, |g (k • P)|) fun n ↦ ?_
    have h1 : (2 ^ n) • P = (2 ^ n % m) • P := by
      conv_lhs => rw [← Nat.mod_add_div (2 ^ n) m, add_smul, mul_comm, mul_smul, hmP, smul_zero,
        add_zero]
    have h2 := iter g hd P n
    have h3 : (4 : ℝ) ^ n * |g P| = |g ((2 ^ n % m) • P)| := by
      rw [← h1, h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n)]
    rw [h3]
    exact Finset.single_le_sum (f := fun k ↦ |g (k • P)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  · rintro f hf ⟨M, hM⟩
    funext P
    refine sub_eq_zero.mp (eq_zero_of_bdd _ (M + C / 9) fun n ↦ ?_)
    have h3 : (4 : ℝ) ^ n * |f P - g P| = |f ((2 ^ n) • P) - g ((2 ^ n) • P)| := by
      rw [iter f hf, iter g hd, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n)]
    rw [h3]
    have a := abs_le.mp (hM ((2 ^ n) • P))
    have b := abs_le.mp (hb ((2 ^ n) • P))
    exact abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
