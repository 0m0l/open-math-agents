import OMAStatements.S_mo_383141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383141.main := by
  intro a c hc ha hac hz
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.2 ha
  set z := (c - 2) / (a - 1)
  have hP2 : ∀ n, (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1).factorial : ℝ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1)]; push_cast; ring
  have hPc : ∀ n, (ascPochhammer ℝ n).eval c ≠ 0 := fun n h => by
    obtain ⟨k, -, hk⟩ := (ascPochhammer_eval_eq_zero_iff n c).1 h; exact hc k (by linarith)
  set t : ℕ → ℝ := fun n => (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval c * z ^ n
  have hs : ∀ n : ℕ, ((n.factorial⁻¹ : ℝ) * (ascPochhammer ℝ n).eval a *
      (ascPochhammer ℝ n).eval 2 * ((ascPochhammer ℝ n).eval c)⁻¹) • z ^ n = (n + 1) * t n := fun n => by
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [hP2, smul_eq_mul, Nat.factorial_succ]; push_cast; dsimp only [t]; field_simp
  have hrad : (1 : ENNReal) ≤ (ordinaryHypergeometricSeries ℝ a 2 c).radius := by
    by_cases h : ∃ k : ℕ, (k : ℝ) = -a
    · obtain ⟨k, hk⟩ := h
      rw [show a = -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₁]; exact le_top
    · push Not at h; rw [ordinaryHypergeometricSeries_radius_eq_one]
      exact fun k => ⟨h k, by linarith [k.cast_nonneg (α := ℝ)], fun e => hc k (by linarith)⟩
  have hx : z ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a 2 c).radius :=
    mem_eball_zero_iff.2 (lt_of_lt_of_le (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_lt_one.2 hz) hrad)
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) * t n :=
    Summable.of_norm (((ordinaryHypergeometricSeries ℝ a 2 c).summable_norm_apply hx).congr
      fun n => by rw [ordinaryHypergeometricSeries_apply_eq, hs])
  have ht : Summable t := Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => (le_mul_of_one_le_left (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith [n.cast_nonneg (α := ℝ)])).trans_eq (norm_mul _ _).symm)
    hsum.norm)
  have hnt : Summable fun n : ℕ => (n : ℝ) * t n := (hsum.sub ht).congr fun n => by ring
  set G := ∑' n : ℕ, t n; set N := ∑' n : ℕ, (n : ℝ) * t n
  have hG : HasSum t G := ht.hasSum; have hN : HasSum (fun n : ℕ => (n : ℝ) * t n) N := hnt.hasSum
  have hrec : ∀ n : ℕ, (c + n) * t (n + 1) = (a + n) * z * t n := fun n => by
    have := hPc n; have : c + n ≠ 0 := fun h => hc n (by linarith)
    simp only [t, ascPochhammer_succ_eval]; field_simp; ring
  have h1 : HasSum (fun n : ℕ => (c + n) * t (n + 1)) ((c - 1) * (G - 1) + N) := by
    have hA : HasSum (fun n : ℕ => t (n + 1)) (G - 1) := by simpa [t] using (hasSum_nat_add_iff' 1).2 hG
    have hB : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * t (n + 1)) N := by
      simpa using (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (n : ℝ) * t n)).2 hN
    exact ((hA.mul_left (c - 1)).add hB).congr_fun fun n => by push_cast; ring
  have h2 : HasSum (fun n : ℕ => (c + n) * t (n + 1)) (a * z * G + z * N) :=
    ((hG.mul_left (a * z)).add (hN.mul_left z)).congr_fun fun n => by rw [hrec]; ring
  have key := h1.unique h2
  have hS : HasSum (fun n : ℕ => ((n : ℝ) + 1) * t n) (N + G) :=
    (hN.add hG).congr_fun fun n => by ring
  have hz' : z * (a - 1) = c - 2 := by simp [z]; field_simp
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_congr hs, hS.tsum_eq, eq_div_iff hac]
  linear_combination (a - 1) * key + ((a - 1) * G + N + G) * hz'
