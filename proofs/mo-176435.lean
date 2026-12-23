import OMAStatements.S_mo_176435
import Mathlib

-- Problem: Positively invariant set
-- Upstream: statements/mo-176435.lean (declaration OMA.S_mo_176435.main)
-- Credit: @dzako

/-!
# Disproof of `mo-176435` (Literal Clarified Version with `f_i + g_i = 0`)

Even after imposing the author's comment clarification `f_i + g_i = 0` for all `i = 1, ..., n` (so
that `∑_i (x_i + y_i) = 1` is conserved along trajectories), the set `S` need not be positively
invariant without boundary sign conditions on the faces `x_i = 0`, `x_i = 1`, `y_i = 0`, and
`y_i = c_i`.

We construct a smooth genuinely nonlinear counterexample in dimension `n = 2` with strictly positive
bounds and coupling rates (`c_i = 1`, `a_{ij} = 1`, `b_{ij} = 1` for all `i, j`):
* `f_i(u, v) = (u + v)^2 + 1` and `g_i(u, v) = -((u + v)^2 + 1)`, which are `C^∞` (hence `C¹`),
  genuinely nonlinear, and satisfy `f_i(u, v) + g_i(u, v) = 0` identically.
* Starting from `x_i(0) = 0`, `y_i(0) = 1/2` (`(x(0), y(0)) ∈ S`), the symmetric curve
  `x_i(t) = (5/4) t`, `y_i(t) = 1/2 - (5/4) t` has `x_i(t) + y_i(t) = 1/2` for all `t`, solves the
  coupled ODE system globally, and exits `S` by `t = 1` (`x_0(1) = 5/4 > 1`, `y_0(1) = -3/4 < 0`).
-/

namespace OMA.P_mo_176435

open scoped ContDiff

private def cEx : Fin 2 → ℝ := fun _ => 1
private def aEx : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
private def bEx : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

private def fEx : Fin 2 → ℝ × ℝ → ℝ :=
  fun _ p => (p.1 + p.2) ^ 2 + 1

private def gEx : Fin 2 → ℝ × ℝ → ℝ :=
  fun _ p => -((p.1 + p.2) ^ 2 + 1)

private noncomputable def xTraj (t : ℝ) : Fin 2 → ℝ :=
  fun _ => (5 / 4 : ℝ) * t

private noncomputable def yTraj (t : ℝ) : Fin 2 → ℝ :=
  fun _ => (1 / 2 : ℝ) - (5 / 4 : ℝ) * t

private lemma fEx_contDiff (i : Fin 2) : ContDiff ℝ 1 (fEx i) := by
  unfold fEx
  fun_prop

private lemma gEx_contDiff (i : Fin 2) : ContDiff ℝ 1 (gEx i) := by
  unfold gEx
  fun_prop

private lemma fEx_nonlinear (i : Fin 2) : OMA.S_mo_176435.IsNonlinear (fEx i) := by
  rintro ⟨α, β, γ, h⟩
  have h0 := h 0 0
  have h1 := h 1 0
  have hm1 := h (-1) 0
  simp only [fEx] at h0 h1 hm1
  linarith

private lemma gEx_nonlinear (i : Fin 2) : OMA.S_mo_176435.IsNonlinear (gEx i) := by
  rintro ⟨α, β, γ, h⟩
  have h0 := h 0 0
  have h1 := h 1 0
  have hm1 := h (-1) 0
  simp only [gEx] at h0 h1 hm1
  linarith

private lemma fgEx_sum_zero (i : Fin 2) (u v : ℝ) : fEx i (u, v) + gEx i (u, v) = 0 := by
  simp [fEx, gEx]

private lemma traj_sol (T : ℝ) :
    OMA.S_mo_176435.IsSolutionOn aEx bEx fEx gEx (Set.Icc 0 T) xTraj yTraj := by
  intro t _ht i
  constructor
  · have hx_eq : OMA.S_mo_176435.xRHS aEx fEx (xTraj t) (yTraj t) i = 5 / 4 := by
      unfold OMA.S_mo_176435.xRHS aEx fEx xTraj yTraj
      ring
    rw [hx_eq]
    have hd : HasDerivAt (fun s : ℝ => (5 / 4 : ℝ) * s) (5 / 4) t := by
      simpa using (hasDerivAt_id t).const_mul (5 / 4 : ℝ)
    exact hd.hasDerivWithinAt
  · have hy_eq : OMA.S_mo_176435.yRHS bEx gEx (xTraj t) (yTraj t) i = -(5 / 4 : ℝ) := by
      unfold OMA.S_mo_176435.yRHS bEx gEx xTraj yTraj
      ring
    rw [hy_eq]
    have hd : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) - (5 / 4 : ℝ) * s) (-(5 / 4 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (5 / 4 : ℝ)).const_sub (1 / 2 : ℝ)
    exact hd.hasDerivWithinAt

private lemma traj_init : OMA.S_mo_176435.InStateSet cEx (xTraj 0) (yTraj 0) := by
  refine ⟨?_, ?_⟩
  · intro i
    simp [cEx, xTraj, yTraj]
    norm_num
  · simp [xTraj, yTraj]

private lemma traj_leaves : ¬ OMA.S_mo_176435.InStateSet cEx (xTraj 1) (yTraj 1) := by
  intro h
  have h0 := (h.1 0).1.2
  simp [xTraj] at h0
  linarith

theorem not_main :
    ¬ (∀ (n : ℕ), 1 ≤ n →
      ∀ (c : Fin n → ℝ), (∀ i, 0 ≤ c i) →
      ∀ (a b : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ a i j) → (∀ i j, 0 ≤ b i j) →
      ∀ (f g : Fin n → ℝ × ℝ → ℝ),
        (∀ i, ContDiff ℝ 1 (f i)) → (∀ i, ContDiff ℝ 1 (g i)) →
        (∀ i, OMA.S_mo_176435.IsNonlinear (f i)) → (∀ i, OMA.S_mo_176435.IsNonlinear (g i)) →
        (∀ i u v, f i (u, v) + g i (u, v) = 0) →
        OMA.S_mo_176435.IsPositivelyInvariant c a b f g) := by
  intro hpred
  have hinv := hpred 2 (by omega) cEx (fun _ => by simp [cEx])
    aEx bEx (fun _ _ => by simp [aEx]) (fun _ _ => by simp [bEx])
    fEx gEx fEx_contDiff gEx_contDiff fEx_nonlinear gEx_nonlinear fgEx_sum_zero
  have h1 := hinv 1 (by norm_num) xTraj yTraj (traj_sol 1) traj_init 1 ⟨by norm_num, by norm_num⟩
  exact traj_leaves h1

end OMA.P_mo_176435

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176435.main) :=
  OMA.P_mo_176435.not_main
