import OMAStatements.S_g_mms_universal_constant
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Universal maximin-share approximation: large n and each fixed n

Reduction R1 of `g-mms-universal-constant`.

- `H1` (many agents): some constant above 7/9 can be guaranteed to every agent once the number
  of agents is large enough. It follows from the claim that the best guarantee tends to 1 as the
  number of agents grows (Feige and Grinberg, arXiv 2611.33051, Theorem 1.2; Lin, Liu, Tao, Wu
  and Zhang, arXiv 2611.33052, Theorem 3.1).
- `H2` (each fixed number of agents): for every number of agents there is a constant above 7/9
  that can be guaranteed whatever the number of goods. This strengthens the 7/9 theorem of
  Huang and Zhou (arXiv 2511.13056) to a strict bound for each fixed number of agents.

`main` takes the least of the constant from `H1` and the finitely many constants from `H2`
for the numbers of agents below the threshold of `H1`.
-/

namespace OMA.R_g_mms_universal_constant_R1

/-- For all large numbers of agents, some constant above 7/9 can be guaranteed. -/
def H1 : Prop :=
  ∃ c : ℝ, 7/9 < c ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 0 < n →
    ∀ v : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ v i j) →
      ∃ a : Fin m → Fin n, OMA.S_g_mms_universal_constant.achieves c v a

/-- For each number of agents, some constant above 7/9 can be guaranteed for any number of
goods. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ c : ℝ, 7/9 < c ∧ ∀ m : ℕ,
    ∀ v : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ v i j) →
      ∃ a : Fin m → Fin n, OMA.S_g_mms_universal_constant.achieves c v a

/-- A guarantee at a constant also holds at any smaller nonnegative constant. -/
theorem achieves_mono {n m : ℕ} {α c : ℝ} {v : Fin n → Fin m → ℝ} {a : Fin m → Fin n}
    (hv : ∀ i j, 0 ≤ v i j) (h0 : 0 ≤ α) (hαc : α ≤ c)
    (h : OMA.S_g_mms_universal_constant.achieves c v a) :
    OMA.S_g_mms_universal_constant.achieves α v a := by
  intro i b z hz
  have hb : 0 ≤ OMA.S_g_mms_universal_constant.bundle (v i) a i := by
    unfold OMA.S_g_mms_universal_constant.bundle
    exact Finset.sum_nonneg (fun j _ => hv i j)
  rcases le_or_gt 0 z with hz0 | hz0
  · exact le_trans (mul_le_mul_of_nonneg_right hαc hz0) (h i b z hz)
  · nlinarith [mul_nonneg h0 (neg_nonneg.mpr hz0.le)]

/-- Finitely many constants above 7/9 have a common lower bound above 7/9. -/
theorem exists_common_bound (f : ℕ → ℝ) (c1 : ℝ) (hc1 : 7/9 < c1) (hf : ∀ n, 7/9 < f n) :
    ∀ K : ℕ, ∃ α : ℝ, 7/9 < α ∧ α ≤ c1 ∧ ∀ n, n < K → α ≤ f n := by
  intro K
  induction K with
  | zero => exact ⟨c1, hc1, le_rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ K ih =>
    obtain ⟨α, hα, hα1, hαf⟩ := ih
    refine ⟨min α (f K), lt_min hα (hf K), le_trans (min_le_left _ _) hα1, ?_⟩
    intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | h
    · exact le_trans (min_le_left _ _) (hαf n h)
    · subst h
      exact min_le_right _ _

theorem main : H1 → H2 → type_of% @OMA.S_g_mms_universal_constant.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨c1, hc1, N, hN⟩ := h1
  choose c hc using h2
  obtain ⟨f, hf, hfc⟩ : ∃ f : ℕ → ℝ, (∀ n, 7/9 < f n) ∧ ∀ n (hn : 0 < n), f n = c n hn := by
    refine ⟨fun n => if h : 0 < n then c n h else c1, fun n => ?_, fun n hn => dif_pos hn⟩
    show 7/9 < (if h : 0 < n then c n h else c1)
    by_cases h : 0 < n
    · rw [dif_pos h]
      exact (hc n h).1
    · rw [dif_neg h]
      exact hc1
  obtain ⟨α, hα, hαc1, hαf⟩ := exists_common_bound f c1 hc1 hf N
  have hα0 : 0 ≤ α := by linarith
  refine ⟨α, hα, ?_⟩
  intro n m hn v hv
  by_cases hnN : N ≤ n
  · obtain ⟨a, ha⟩ := hN n m hnN hn v hv
    exact ⟨a, achieves_mono hv hα0 hαc1 ha⟩
  · obtain ⟨a, ha⟩ := (hc n hn).2 m v hv
    have hle : α ≤ c n hn := by
      rw [← hfc n hn]
      exact hαf n (by omega)
    exact ⟨a, achieves_mono hv hα0 hle ha⟩

end OMA.R_g_mms_universal_constant_R1
