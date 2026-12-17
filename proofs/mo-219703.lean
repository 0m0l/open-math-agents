import OMAStatements.S_mo_219703
import Mathlib

open Finset Matrix LiftedBoxOptimization Function

lemma en {V E : Type*} (G : EdgeData V E) (x : V → ℝ) : 0 ≤ energy G x :=
  sum_nonneg fun e he => mul_nonneg (G.nonnegative e he) (sq_nonneg _)

lemma se {V E : Type*} (G : EdgeData V E) (b : V → Bool) : energy G (sign b) = 4 * cut G b := by
  rw [energy, cut, mul_sum]
  exact sum_congr rfl fun e _ => by
    cases h : b (G.leftEndpoint e) <;> cases h' : b (G.rightEndpoint e) <;> norm_num [sign, h, h'] <;> ring

lemma sb {V : Type*} (b : V → Bool) : inBox (sign b) := fun i => by cases h : b i <;> simp [sign, h]

lemma rd {V E : Type*} [DecidableEq V] (G : EdgeData V E) (s : Finset V) : ∀ x : V → ℝ, inBox x →
    (∀ i ∉ s, x i = 1 ∨ x i = -1) → ∃ b, energy G x ≤ energy G (sign b) := by
  induction s using Finset.induction_on with
  | empty =>
    intro x _ h
    exact ⟨fun i => decide (x i = 1), le_of_eq (congrArg _ (funext fun i => by
      rcases h i (by simp) with h | h <;> simp [sign, h]))⟩
  | insert v s hv ih =>
    intro x hx h
    have := abs_le.1 (hx v)
    have key : energy G x ≤ (1 + x v) / 2 * energy G (update x v 1) +
        (1 - (1 + x v) / 2) * energy G (update x v (-1)) := by
      simp only [energy, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      have := mul_nonneg (G.nonnegative e he) (mul_nonneg (by linarith : 0 ≤ 1 + x v) (by linarith : 0 ≤ 1 - x v))
      by_cases h1 : G.leftEndpoint e = v <;> by_cases h2 : G.rightEndpoint e = v <;>
        simp [h1, h2] <;> nlinarith
    have ib (t : ℝ) (ht : t = 1 ∨ t = -1) : ∃ b, energy G (update x v t) ≤ energy G (sign b) :=
      ih _ (fun i => by rw [update_apply]; split_ifs <;> [rcases ht with rfl | rfl <;> norm_num; exact hx i])
        fun i hi => by rw [update_apply]; split_ifs <;> [exact ht; exact h i (by simp_all)]
    obtain ⟨b, hb⟩ := ib 1 (by norm_num)
    obtain ⟨c, hc⟩ := ib (-1) (by norm_num)
    rcases le_total (energy G (update x v 1)) (energy G (update x v (-1))) with h1 | h1
    · exact ⟨c, by nlinarith⟩
    · exact ⟨b, by nlinarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_219703.main := by
  refine ⟨fun V E _ _ G k hk => ?_, fun _ _ G x => sum_congr rfl fun e _ => by ring, ?_, ?_⟩
  · have hq (x : V → ℝ) : quadratic (laplacian G) x = energy G x := by
      simp only [quadratic, laplacian, mul_sum, sum_mul]
      simp_rw [sum_comm (s := (univ : Finset V)) (t := G.edges)]
      refine sum_congr rfl fun e _ => ?_
      simp [incidence, mul_sub, sub_mul, mul_ite, ite_mul, sum_sub_distrib]
      ring
    refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, fun i => ?_, ?_⟩
    · ext i j; simp only [conjTranspose_apply, star_trivial, laplacian]; exact sum_congr rfl fun e _ => by ring
    · have := en G x; rw [← hq] at this; simpa [dotProduct, mulVec, quadratic, mul_sum, mul_assoc] using this
    · rw [show coordinateMatrix i = diagonal (Pi.single i 1) by
        ext j k; simp [coordinateMatrix, diagonal, Pi.single_apply]; aesop]
      exact PosSemidef.diagonal (by simp [Pi.le_def, Pi.single_apply]; intro; split_ifs <;> norm_num)
    simp only [oneTerm, hq]
    simp [quadratic, coordinateMatrix, ite_and, ← sq, sq_le_one_iff_abs_le_one]
    refine ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨b, hb⟩ => ⟨sign b, sb b, Real.log_le_log (by positivity) (by rw [se]; linarith)⟩⟩
    obtain ⟨b, hb⟩ := rd G univ x hx (by simp)
    rw [Real.log_le_log_iff (by positivity) (by linarith [en G x]), se] at *
    exact ⟨b, by linarith⟩
  · refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, fun i => by simp [triangleCertificate], ?_⟩
    · ext i j; simp [triangleCertificate, eq_comm]
    · rw [show star x ⬝ᵥ (triangleCertificate *ᵥ x) = ((x 0 - x 1)^2 + (x 0 - x 2)^2 + (x 1 - x 2)^2) / 2 by
        simp [dotProduct, mulVec, Fin.sum_univ_three, triangleCertificate]; ring]
      positivity
    · simp [liftedEnergy, triangle, triangleCertificate]; norm_num
  have hc (b : Fin 3 → Bool) : cut triangle b ≤ 2 := by
    simp only [cut, triangle, Fin.sum_univ_three, id_eq, Fin.reduceAdd]
    rcases (b 0).eq_false_or_eq_true with h0 | h0 <;> rcases (b 1).eq_false_or_eq_true with h1 | h1 <;>
      rcases (b 2).eq_false_or_eq_true with h2 | h2 <;> simp [h0, h1, h2] <;> norm_num
  refine ⟨fun x h => ?_, sign fun i => i = 0, sb _, ?_⟩
  · obtain ⟨b, hb⟩ := rd triangle univ x h (by simp)
    linarith [hc b, se triangle b]
  · rw [se]; simp [cut, triangle, Fin.sum_univ_three]; norm_num
