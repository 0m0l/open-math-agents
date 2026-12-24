import OMAStatements.S_arxiv_2012_02244

-- Problem: On the open Toda chain with external forcing (energy conservation and an a priori bound)
-- Upstream: formal-conjectures statements/arxiv-2012.02244.lean:0 (declaration OMA.S_arxiv_2012_02244.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- With N = M + 1 the Hamiltonian is 1/2 sum p^2 + sum_{j : Fin M} exp (q (castSucc j) - q (succ j))
-- + c (q 0 - q last), and sum_i p_i * force_i telescopes against the derivative of the potential, so
-- the energy has zero derivative. The bound follows from (p_0 - p_last)^2 <= 2 sum p_i^2.

namespace OMA.Arxiv201202244

open OMA.S_arxiv_2012_02244

theorem last_eq (M : ℕ) : lastIdx (M + 1) = Fin.last M := Fin.ext (by simp [lastIdx])

theorem H_form (M : ℕ) (c : ℝ) (q p : Fin (M + 1) → ℝ) :
    H (M + 1) c q p = 1 / 2 * ∑ i, p i ^ 2 +
      ∑ j : Fin M, Real.exp (q j.castSucc - q j.succ) + c * (q 0 - q (Fin.last M)) := by
  unfold H
  rw [last_eq, Fin.sum_univ_castSucc (f := fun i : Fin (M + 1) =>
    if h : i.val + 1 < M + 1 then Real.exp (q i - q ⟨i.val + 1, h⟩) else 0)]
  have h1 : ∀ j : Fin M, (if h : (j.castSucc : Fin (M + 1)).val + 1 < M + 1 then
      Real.exp (q j.castSucc - q ⟨(j.castSucc : Fin (M + 1)).val + 1, h⟩) else 0) =
      Real.exp (q j.castSucc - q j.succ) := by
    intro j
    have hj : (j.castSucc : Fin (M + 1)).val + 1 < M + 1 := by simp
    rw [dif_pos hj]
    rfl
  simp only [h1]
  simp

theorem pF_form (M : ℕ) (c : ℝ) (q p : Fin (M + 1) → ℝ) :
    ∑ i, p i * force (M + 1) c q i =
      -(∑ j : Fin M, Real.exp (q j.castSucc - q j.succ) * p j.castSucc) +
        ∑ j : Fin M, Real.exp (q j.castSucc - q j.succ) * p j.succ - c * p 0 +
        c * p (Fin.last M) := by
  have hA : ∑ i : Fin (M + 1), p i *
      (if h : i.val + 1 < M + 1 then -Real.exp (q i - q ⟨i.val + 1, h⟩) else 0) =
      -(∑ j : Fin M, Real.exp (q j.castSucc - q j.succ) * p j.castSucc) := by
    rw [Fin.sum_univ_castSucc, ← Finset.sum_neg_distrib]
    have h1 : ∀ j : Fin M, p j.castSucc *
        (if h : (j.castSucc : Fin (M + 1)).val + 1 < M + 1 then
          -Real.exp (q j.castSucc - q ⟨(j.castSucc : Fin (M + 1)).val + 1, h⟩) else 0) =
        -(Real.exp (q j.castSucc - q j.succ) * p j.castSucc) := by
      intro j
      have hj : (j.castSucc : Fin (M + 1)).val + 1 < M + 1 := by simp
      rw [dif_pos hj]
      show p j.castSucc * -Real.exp (q j.castSucc - q j.succ) = _
      ring
    simp only [h1]
    simp
  have hB : ∑ i : Fin (M + 1), p i *
      (if h : 0 < i.val then Real.exp (q ⟨i.val - 1, by omega⟩ - q i) else 0) =
      ∑ j : Fin M, Real.exp (q j.castSucc - q j.succ) * p j.succ := by
    rw [Fin.sum_univ_succ]
    have h1 : ∀ j : Fin M, p j.succ *
        (if h : 0 < (j.succ : Fin (M + 1)).val then
          Real.exp (q ⟨(j.succ : Fin (M + 1)).val - 1, by omega⟩ - q j.succ) else 0) =
        Real.exp (q j.castSucc - q j.succ) * p j.succ := by
      intro j
      have hj : 0 < (j.succ : Fin (M + 1)).val := by simp
      rw [dif_pos hj]
      have e : (⟨(j.succ : Fin (M + 1)).val - 1, by omega⟩ : Fin (M + 1)) = j.castSucc :=
        Fin.ext (by simp)
      rw [e]
      ring
    simp only [h1]
    simp
  have hC : ∑ i : Fin (M + 1), p i * (if i.val = 0 then -c else 0) = -(c * p 0) := by
    rw [Fin.sum_univ_succ]
    simp
    ring
  have hD : ∑ i : Fin (M + 1), p i * (if i.val + 1 = M + 1 then c else 0) =
      c * p (Fin.last M) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ j : Fin M, ¬ ((j.castSucc : Fin (M + 1)).val + 1 = M + 1) := by
      intro j
      have := j.isLt
      simp
      omega
    have h2 : ∀ j : Fin M, p j.castSucc *
        (if (j.castSucc : Fin (M + 1)).val + 1 = M + 1 then c else 0) = 0 := fun j => by
      rw [if_neg (h1 j)]
      ring
    simp only [h2]
    simp [mul_comm]
  unfold force
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hA, hB, hC, hD]
  ring

end OMA.Arxiv201202244

open OMA.Arxiv201202244 OMA.S_arxiv_2012_02244 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02244.main := by
  intro N _ hN c hc q p hq hp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  have hderiv : ∀ t, HasDerivAt (fun s => H (M + 1) c (q s) (p s)) 0 t := by
    intro t
    have e : (fun s => H (M + 1) c (q s) (p s)) = fun s => 1 / 2 * ∑ i, p s i ^ 2 +
        ∑ j : Fin M, Real.exp (q s j.castSucc - q s j.succ) + c * (q s 0 - q s (Fin.last M)) :=
      funext fun s => H_form M c (q s) (p s)
    rw [e]
    have h1 : HasDerivAt (fun s => 1 / 2 * ∑ i, p s i ^ 2)
        (1 / 2 * ∑ i, 2 * p t i * force (M + 1) c (q t) i) t := by
      refine (HasDerivAt.fun_sum fun i _ => ?_).const_mul (1 / 2)
      have := (hp t i).fun_pow 2
      simpa using this
    have h2 : HasDerivAt (fun s => ∑ j : Fin M, Real.exp (q s j.castSucc - q s j.succ))
        (∑ j : Fin M, Real.exp (q t j.castSucc - q t j.succ) * (p t j.castSucc - p t j.succ)) t :=
      HasDerivAt.fun_sum fun j _ => ((hq t j.castSucc).sub (hq t j.succ)).exp
    have h3 : HasDerivAt (fun s => c * (q s 0 - q s (Fin.last M)))
        (c * (p t 0 - p t (Fin.last M))) t := ((hq t 0).sub (hq t (Fin.last M))).const_mul c
    have h4 := (h1.add h2).add h3
    have hz : 1 / 2 * ∑ i, 2 * p t i * force (M + 1) c (q t) i +
        ∑ j : Fin M, Real.exp (q t j.castSucc - q t j.succ) * (p t j.castSucc - p t j.succ) +
        c * (p t 0 - p t (Fin.last M)) = 0 := by
      have h5 : ∑ i, 2 * p t i * force (M + 1) c (q t) i =
          2 * ∑ i, p t i * force (M + 1) c (q t) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h5, pF_form]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hz] at h4
    exact h4
  have hconst : ∀ t, H (M + 1) c (q t) (p t) = H (M + 1) c (q 0) (p 0) := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt) (fun s => (hderiv s).deriv) t 0
  refine ⟨hconst, fun t => ?_⟩
  rw [last_eq, ((hq t 0).fun_sub (hq t (Fin.last M))).deriv, ← hconst t, H_form]
  have h0l : (0 : Fin (M + 1)) ≠ Fin.last M := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hsum : p t 0 ^ 2 + p t (Fin.last M) ^ 2 ≤ ∑ i, p t i ^ 2 := by
    have e : p t 0 ^ 2 + p t (Fin.last M) ^ 2 =
        ∑ i ∈ ({0, Fin.last M} : Finset (Fin (M + 1))), p t i ^ 2 := (Finset.sum_pair (f := fun i => p t i ^ 2) h0l).symm
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
  have hexp : 0 ≤ ∑ j : Fin M, Real.exp (q t j.castSucc - q t j.succ) :=
    Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  nlinarith [sq_nonneg (p t 0 + p t (Fin.last M))]
