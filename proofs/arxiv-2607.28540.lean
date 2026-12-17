import OMAStatements.S_arxiv_2607_28540
import Mathlib

open OMA.S_arxiv_2607_28540

namespace A2607

lemma nsq_snoc {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    nsq (Fin.snoc x c : Fin (n + 1) → ℝ) = nsq x + c ^ 2 := by
  simp [nsq, Fin.sum_univ_castSucc]

lemma cont_snoc {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : Continuous g) :
    Continuous (fun x : Fin n → ℝ => (Fin.snoc x (g x) : Fin (n + 1) → ℝ)) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simpa using hg
  | cast j => simpa using continuous_apply j

lemma cont_nsq (n : ℕ) : Continuous (fun x : Fin n → ℝ => nsq x) := by
  unfold nsq; fun_prop

lemma on_sphere {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ D n) :
    nsq (sigma n x) = 1 ∧ nsq (tau n x) = 1 := by
  have h : 0 ≤ 1 - nsq x := by simp only [D, Set.mem_setOf_eq] at hx; linarith
  refine ⟨?_, ?_⟩
  · rw [sigma, nsq_snoc, Real.sq_sqrt h]; ring
  · rw [tau, nsq_snoc, neg_sq, Real.sq_sqrt h]; ring

lemma agree {n : ℕ} {y : Fin (n + 1) → ℝ} (hy : nsq y = 1) :
    sigma (n + 1) y = tau (n + 1) y := by
  simp [sigma, tau, hy]

end A2607

open A2607

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28540.main := by
  intro n
  have hc : Continuous fun x : Fin n → ℝ => Real.sqrt (1 - nsq x) :=
    Real.continuous_sqrt.comp (continuous_const.sub (cont_nsq n))
  refine ⟨cont_snoc _ hc, cont_snoc _ hc.neg, ?_, ?_, fun x hx => on_sphere hx, ?_⟩
  · intro x hx
    show nsq (sigma n x) ≤ 1
    rw [(on_sphere hx).1]
  · intro x hx
    show nsq (tau n x) ≤ 1
    rw [(on_sphere hx).2]
  · intro x hx
    exact ⟨agree (on_sphere hx).1, (agree (on_sphere hx).2).symm⟩
