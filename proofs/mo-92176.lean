import OMAStatements.S_mo_92176
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

namespace OMA.S_mo_92176

private def transcript {m : ℕ} : {R : ℕ} → ParallelTree m R →
    Equiv.Perm (Fin (2 * m)) → Fin R → (Fin m → Bool)
  | 0, .leaf _, _ => Fin.elim0
  | _ + 1, .node pairs next, σ =>
      let answers := fun i => decide (σ (pairs i).1 < σ (pairs i).2)
      Fin.cons answers (transcript (next answers) σ)

private theorem eval_eq_of_transcript_eq {m R : ℕ} (T : ParallelTree m R)
    (σ τ : Equiv.Perm (Fin (2 * m))) (h : transcript T σ = transcript T τ) :
    evalTree T σ = evalTree T τ := by
  induction T with
  | leaf out => rfl
  | @node R pairs next ih =>
      let a := fun i : Fin m => decide (σ (pairs i).1 < σ (pairs i).2)
      let b := fun i : Fin m => decide (τ (pairs i).1 < τ (pairs i).2)
      change Fin.cons (α := fun _ : Fin (R + 1) => Fin m → Bool) a (transcript (next a) σ) =
        Fin.cons (α := fun _ => Fin m → Bool) b (transcript (next b) τ) at h
      have hab : a = b := by
        simpa only [Fin.cons_zero] using congrFun h 0
      change evalTree (next a) σ = evalTree (next b) τ
      rw [← hab] at h ⊢
      apply ih a
      funext i
      simpa only [Fin.cons_succ] using congrFun h i.succ

private theorem tree_bound (m R : ℕ) (T : ParallelTree m R)
    (h : ∀ σ, evalTree T σ = σ) : (2 * m).factorial ≤ 2 ^ (m * R) := by
  have hc := Fintype.card_le_of_injective (transcript T) (by
    intro σ τ heq
    simpa only [h] using eval_eq_of_transcript_eq T σ τ heq)
  simpa only [Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, pow_mul] using hc

private theorem factorial_bound (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (show 0 ≤ (n : ℝ) by positivity) n
  have hp : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  rw [hp] at h
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).2
  have h' := (div_le_iff₀ (show 0 < (n.factorial : ℝ) by positivity)).1 h
  simpa only [mul_comm] using h'

private theorem round_bound (m R : ℕ) (T : ParallelTree m R) (hm : 1 ≤ m)
    (h : ∀ σ, evalTree T σ = σ) :
    2 * (Real.log (2 * (m : ℝ)) / Real.log 2) - 2 / Real.log 2 ≤ (R : ℝ) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc : ((2 * m).factorial : ℝ) ≤ (2 : ℝ) ^ (m * R) := by
    exact_mod_cast tree_bound m R T h
  have hp : 0 < 2 * (m : ℝ) / Real.exp 1 := by positivity
  have hb := (factorial_bound (2 * m)).trans hc
  push_cast at hb
  have hl := Real.log_le_log (pow_pos hp _) hb
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_exp] at hl
  push_cast at hl
  have hl' : (2 * Real.log (2 * (m : ℝ)) - 2) * (m : ℝ) ≤
      ((R : ℝ) * Real.log 2) * (m : ℝ) := by
    nlinarith only [hl]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← mul_div_assoc, div_sub_div_same]
  exact (div_le_iff₀ hlog).2 ((mul_le_mul_iff_left₀ hmpos).1 hl')

end OMA.S_mo_92176

theorem OMA.solution : type_of% @OMA.S_mo_92176.main :=
  ⟨OMA.S_mo_92176.tree_bound, OMA.S_mo_92176.factorial_bound, OMA.S_mo_92176.round_bound⟩
