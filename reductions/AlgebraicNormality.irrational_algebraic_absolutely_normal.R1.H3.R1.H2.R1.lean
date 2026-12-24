import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1
import Mathlib.Tactic

/-!
# Normality from pair collisions and their extension law

Pick two starting positions independently from the same prefix. Record only
whether their blocks agree, without prescribing any of the digits. The first
input calibrates the probability of a one-digit match. The second asks that
extending a match cost asymptotically the same factor as a fresh match.

Double counting identifies the excess collision probability over the
uniform value with the sum of squared frequency errors. In particular
one scalar estimate controls every word of the given length.
-/

namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1_H2_R1

open NormalNumber Finset Filter
open scoped Topology

private noncomputable def collision (b : ℕ) (x : ℝ) (k n : ℕ) : ℝ :=
  (∑ i ∈ range n, ∑ j ∈ range n,
    if ∀ t : Fin k, digitSeq b x (i + t.val) = digitSeq b x (j + t.val)
    then (1 : ℝ) else 0) / (n : ℝ)^2

/-- Two random digits agree with limiting probability equal to the reciprocal base. -/
def H1 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 / 2 → IsIntegral ℤ x → Irrational x →
    ∀ b : ℕ, 2 ≤ b → (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) →
      Tendsto (collision b x 1) atTop (𝓝 (1 / (b : ℝ)))

/-- The extension law compares empirical probabilities only. It does not
prescribe the one-digit distribution. -/
def H2 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 / 2 → IsIntegral ℤ x → Irrational x →
    ∀ b : ℕ, 2 ≤ b → (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) →
      ∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n => collision b x (k+1) n -
          collision b x k n * collision b x 1 n) atTop (𝓝 0)

section Counting

variable {α : Type} [Fintype α] [DecidableEq α]

private noncomputable def freq (f : ℕ → α) (n : ℕ) (a : α) : ℝ :=
  ((range n).filter (fun i => f i = a)).card / (n : ℝ)

private theorem total (f : ℕ → α) {n : ℕ} (hn : 0 < n) :
    ∑ a, freq f n a = 1 := by
  unfold freq
  simp only [← sum_boole, ← sum_div]
  rw [sum_comm]
  simp [hn.ne']

private theorem pairs (f : ℕ → α) (n : ℕ) :
    ∑ a, (freq f n a)^2 =
      (∑ i ∈ range n, ∑ j ∈ range n, if f i = f j then (1 : ℝ) else 0) / (n : ℝ)^2 := by
  unfold freq
  simp only [div_pow, ← sum_div, ← sum_boole]
  congr 1
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [eq_comm]

private theorem error_le (f : ℕ → α) {n : ℕ} (hn : 0 < n)
    (a : α) (u : ℝ) (hu : (Fintype.card α : ℝ) * u = 1) :
    (freq f n a - u)^2 ≤ (∑ c, (freq f n c)^2) - u := by
  calc
    _ ≤ ∑ c, (freq f n c - u)^2 :=
      single_le_sum (f := fun c => (freq f n c - u)^2)
        (fun _ _ => sq_nonneg _) (mem_univ a)
    _ = _ := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
        total f hn, sum_const, card_univ, nsmul_eq_mul]
      linear_combination u * hu

end Counting

private noncomputable def word {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (k i : ℕ) : Fin k → Fin b :=
  fun t => ⟨digitSeq b x (i + t.val), Nat.mod_lt _ (by omega)⟩

private theorem energy {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (k n : ℕ) :
    ∑ a, (freq (word hb x k) n a)^2 = collision b x k n := by
  rw [pairs]
  unfold collision
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [funext_iff, Fin.ext_iff, word]

theorem main : H1 → H2 →
    OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1.H2 := by
  intro first extend x hx hy hi hir b hb hbase k w hw
  have one := first x hx hy hi hir b hb hbase
  have law := extend x hx hy hi hir b hb hbase
  have limit (m : ℕ) : Tendsto (collision b x m) atTop (𝓝 (1 / (b : ℝ)^m)) := by
    induction m with
    | zero =>
      rw [pow_zero, div_one]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp [collision, sq, hn.ne']
    | succ m ih =>
      by_cases hm : m = 0
      · simpa [hm] using one
      have h := (law m (by omega)).add (ih.mul one)
      simpa only [sub_add_cancel, zero_add, div_mul_div_comm, one_mul, pow_succ] using h
  let a : Fin k → Fin b := fun j => ⟨w j, hw j⟩
  let u : ℝ := 1 / (b : ℝ)^k
  have hu : (Fintype.card (Fin k → Fin b) : ℝ) * u = 1 := by
    simp [u, show b ≠ 0 by omega]
  have hf : Tendsto (fun n => freq (word hb x k) n a) atTop (𝓝 u) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have close := (limit k).eventually (gt_mem_nhds (show u < u + ε^2 by nlinarith))
    filter_upwards [close, eventually_gt_atTop (0 : ℕ)] with n hc hn
    have he := error_le (word hb x k) hn a u hu
    rw [energy] at he
    change collision b x k n < u + ε^2 at hc
    rw [Real.dist_eq]
    nlinarith [sq_abs (freq (word hb x k) n a - u)]
  refine hf.congr fun n => ?_
  unfold freq
  congr 3
  apply filter_congr
  intro i _
  simp only [funext_iff, Fin.ext_iff, word, a]

end OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1_H2_R1
