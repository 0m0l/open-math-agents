import OMAStatements.S_arxiv_2404_05878
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2404_05878

lemma nd {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (x : Fin m → ℝ) (hx : x ≠ 0) (Q : ℝ) (h : intForm adj x = -Q)
    (hQ : 0 ≤ Q) (h0 : Q = 0 → ∀ i, x i = 0) : intForm adj x < 0 := by
  rcases lt_or_eq_of_le hQ with h1 | h1
  · linarith
  · exact absurd (funext (h0 h1.symm)) hx

lemma dsum (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (m+4), ∑ j ∈ Finset.range (m+4), (if i+1 = j ∧ j ≤ m+2 then f i * f j else 0)
      = ∑ i ∈ Finset.range (m+2), f i * f (i+1) := by
  have : ∀ i, ∑ j ∈ Finset.range (m+4), (if i+1 = j ∧ j ≤ m+2 then f i * f j else 0)
      = if i < m+2 then f i * f (i+1) else 0 := by
    intro i
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> first | rfl | omega
  simp only [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext i
  simp
  omega

lemma dd (m : ℕ) (x : Fin (m+4) → ℝ) (hx : x ≠ 0) : intForm (adjD (m+4)) x < 0 := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ i : Fin (m+4), x i = f i.val :=
    ⟨fun i => if h : i < m+4 then x ⟨i, h⟩ else 0, fun i => by simp⟩
  apply nd (adjD (m+4)) x hx (f 0 ^2 + (∑ i ∈ Finset.range (m+1), (f i - f (i+1))^2)
    + (f (m+1) - f (m+2) - f (m+3))^2 + (f (m+2) - f (m+3))^2)
  · have key : ∀ v w : Fin (m+4), (if adjD (m+4) v w then x w else 0) * x v =
        (if v.val+1 = w.val ∧ w.val ≤ m+2 then f v.val * f w.val else 0)
        + (if w.val+1 = v.val ∧ v.val ≤ m+2 then f w.val * f v.val else 0)
        + (if v.val = m+1 then (if w.val = m+3 then f (m+1) * f (m+3) else 0) else 0)
        + (if w.val = m+1 then (if v.val = m+3 then f (m+1) * f (m+3) else 0) else 0) := by
      intro v w
      have e1 : m+4-2 = m+2 := by omega
      have e2 : m+4-3 = m+1 := by omega
      have e3 : m+4-1 = m+3 := by omega
      simp only [adjD, e1, e2, e3, hf]
      by_cases h1 : v.val+1 = w.val ∧ w.val ≤ m+2
      · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by omega), ← ite_and, ← ite_and, if_neg (by omega), if_neg (by omega)]
        ring
      by_cases h2 : w.val+1 = v.val ∧ v.val ≤ m+2
      · rw [if_pos (Or.inr (Or.inl h2)), if_neg h1, if_pos h2, ← ite_and, ← ite_and, if_neg (by omega), if_neg (by omega)]
        ring
      by_cases h3 : v.val = m+1 ∧ w.val = m+3
      · rw [if_pos (Or.inr (Or.inr (Or.inl h3))), if_neg h1, if_neg h2, ← ite_and, ← ite_and, if_pos h3, if_neg (by omega), h3.1, h3.2]
        ring
      by_cases h4 : w.val = m+1 ∧ v.val = m+3
      · rw [if_pos (Or.inr (Or.inr (Or.inr h4))), if_neg h1, if_neg h2, ← ite_and, ← ite_and, if_neg h3, if_pos h4, h4.1, h4.2]
        ring
      rw [if_neg (by tauto), if_neg h1, if_neg h2, ← ite_and, ← ite_and, if_neg h3, if_neg h4]
      ring
    have hI : intForm (adjD (m+4)) x = -2 * ∑ v : Fin (m+4), f v.val ^2
        + ∑ v : Fin (m+4), ∑ w : Fin (m+4), (if adjD (m+4) v w then x w else 0) * x v := by
      unfold intForm
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_filter, ← Finset.sum_mul, hf v]
      ring
    rw [hI]
    simp only [key, Finset.sum_add_distrib]
    simp only [Fin.sum_univ_eq_sum_range (fun i => f i ^2)]
    have c1 : ∀ g : ℕ → ℕ → ℝ, ∑ v : Fin (m+4), ∑ w : Fin (m+4), g v.val w.val
        = ∑ i ∈ Finset.range (m+4), ∑ j ∈ Finset.range (m+4), g i j := by
      intro g
      rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (m+4), g i j)]
      exact Finset.sum_congr rfl (fun v _ => Fin.sum_univ_eq_sum_range (fun j => g v.val j) _)
    rw [c1 (fun i j => if i+1 = j ∧ j ≤ m+2 then f i * f j else 0),
      c1 (fun i j => if j+1 = i ∧ i ≤ m+2 then f j * f i else 0),
      c1 (fun i j => if i = m+1 then (if j = m+3 then f (m+1) * f (m+3) else 0) else 0),
      c1 (fun i j => if j = m+1 then (if i = m+3 then f (m+1) * f (m+3) else 0) else 0)]
    rw [Finset.sum_comm (f := fun i j => if j+1 = i ∧ i ≤ m+2 then f j * f i else 0),
      Finset.sum_comm (f := fun i j => if j = m+1 then (if i = m+3 then f (m+1) * f (m+3) else 0) else 0)]
    rw [dsum]
    have c2 : ∑ i ∈ Finset.range (m+4), ∑ j ∈ Finset.range (m+4),
        (if i = m+1 then (if j = m+3 then f (m+1) * f (m+3) else 0) else 0) = f (m+1) * f (m+3) := by
      simp [← ite_and, ite_and]
    rw [c2]
    have sq : ∀ k, ∑ i ∈ Finset.range (k+1), (f i - f (i+1))^2
        = 2 * (∑ i ∈ Finset.range (k+1), f i^2) - f 0^2 + f (k+1)^2 - 2 * ∑ i ∈ Finset.range (k+1), f i * f (i+1) := by
      intro k
      induction k with
      | zero => simp; ring
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => f i^2) (k+1),
          Finset.sum_range_succ (fun i => f i * f (i+1)) (k+1)]
        ring
    rw [sq m]
    simp only [Finset.sum_range_succ _ (m+3), Finset.sum_range_succ _ (m+2), Finset.sum_range_succ _ (m+1)]
    ring
  · have := Finset.sum_nonneg (s := Finset.range (m+1)) (fun i _ => sq_nonneg (f i - f (i+1)))
    positivity
  · intro h i
    have hs := Finset.sum_nonneg (s := Finset.range (m+1)) (fun i _ => sq_nonneg (f i - f (i+1)))
    have a := sq_nonneg (f 0)
    have b := sq_nonneg (f (m+1) - f (m+2) - f (m+3))
    have c := sq_nonneg (f (m+2) - f (m+3))
    have h0 : f 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have h1 : ∑ i ∈ Finset.range (m+1), (f i - f (i+1))^2 = 0 := by linarith
    have h2 : f (m+1) - f (m+2) - f (m+3) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have h3 : f (m+2) - f (m+3) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at h1
    have hz : ∀ j, j ≤ m+1 → f j = 0 := by
      intro j
      induction j with
      | zero => intro _; exact h0
      | succ j ih =>
        intro hj
        have := pow_eq_zero_iff two_ne_zero |>.mp (h1 j (Finset.mem_range.mpr (by omega)))
        linarith [ih (by omega)]
    have h4 := hz (m+1) le_rfl
    rw [hf]
    have := i.isLt
    by_cases hi : i.val ≤ m+1
    · exact hz _ hi
    by_cases hi2 : i.val = m+2
    · rw [hi2]; linarith
    have : i.val = m+3 := by omega
    rw [this]; linarith

lemma triv {k : ℕ} (adj : Fin k → Fin k → Prop) [DecidableRel adj] (b s : Fin k → ℤ)
    (h : isComplementData adj b s) (c p q r : Fin k)
    (hc : Finset.univ.filter (fun w => adj c w) = {p, q, r}) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (conn : (∀ u v, adj u v → b u = 0 → b v = 0) → ∀ u, b u = 0 → ∀ v, b v = 0)
    (hp : adj c p) (hq : adj c q) (hr : adj c r) : b = 0 ∧ s = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have step : ∀ u v, adj u v → b u = 0 → b v = 0 := by
    intro u v huv hu
    have e := h3 u
    unfold matVecInt at e
    rw [hu] at e
    have hn : 0 ≤ ∑ w ∈ Finset.univ.filter (fun w => adj u w), b w :=
      Finset.sum_nonneg (fun w _ => (h1 w).1)
    have hz : ∑ w ∈ Finset.univ.filter (fun w => adj u w), b w = 0 := by
      have := h2 u
      omega
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => (h1 w).1)).mp hz v (by simp [huv])
  have all : ∀ v, b v = 0 := by
    by_cases hz : ∃ u, b u = 0
    · obtain ⟨u, hu⟩ := hz
      exact conn step u hu
    · exfalso
      have one : ∀ v, b v = 1 := by
        intro v
        have := h1 v
        have : b v ≠ 0 := fun e => hz ⟨v, e⟩
        omega
      have e := h3 c
      unfold matVecInt at e
      rw [hc, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at e
      simp only [one] at e
      have := h2 c
      omega
  refine ⟨funext all, funext (fun v => ?_)⟩
  have e := h3 v
  simpa [matVecInt, all] using e

lemma conn {k : ℕ} (adj : Fin k → Fin k → Prop) (b : Fin k → ℤ) (t : ℕ) (ht : t + 2 < k)
    (spine : ∀ u v : Fin k, u.val + 1 = v.val → v.val ≤ k-2 → adj u v ∧ adj v u)
    (br : ∀ u v : Fin k, u.val = t → v.val = k-1 → adj u v ∧ adj v u)
    (step : ∀ u v, adj u v → b u = 0 → b v = 0) (u : Fin k) (hu : b u = 0) (v : Fin k) : b v = 0 := by
  have down : ∀ j (hj : j < k), j ≤ k-2 → b ⟨j, hj⟩ = 0 → b ⟨0, by omega⟩ = 0 := by
    intro j
    induction j with
    | zero => intro _ _ h; exact h
    | succ j ih =>
      intro hj hj2 h
      exact ih (by omega) (by omega) (step _ _ (spine ⟨j, by omega⟩ ⟨j+1, hj⟩ rfl hj2).2 h)
  have z0 : b ⟨0, by omega⟩ = 0 := by
    by_cases h : u.val ≤ k-2
    · exact down u.val u.isLt h hu
    · have := u.isLt
      have h2 := step _ _ (br ⟨t, by omega⟩ u rfl (by omega)).2 hu
      exact down t (by omega) (by omega) h2
  have up : ∀ j (hj : j < k), j ≤ k-2 → b ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero => intro _ _; exact z0
    | succ j ih =>
      intro hj hj2
      exact step _ _ (spine ⟨j, by omega⟩ ⟨j+1, hj⟩ rfl hj2).1 (ih (by omega) (by omega))
  by_cases h : v.val ≤ k-2
  · exact up v.val v.isLt h
  · have := v.isLt
    exact step _ _ (br ⟨t, by omega⟩ v rfl (by omega)).1 (up t (by omega) (by omega))

lemma e6 (x : Fin 6 → ℝ) (hx : x ≠ 0) : intForm (adjE 6) x < 0 := by
  apply nd (adjE 6) x hx ((2)*(x 0 - x 1/2)^2 + (3/2)*(x 1 - 2*x 2/3)^2 + (2)*(x 5 - x 2/2)^2 + (2)*(x 4 - x 3/2)^2 + (3/2)*(x 3 - 2*x 2/3)^2 + (1/6)*(x 2)^2)
  · simp [intForm, Finset.sum_filter, Fin.sum_univ_succ, adjE]
    ring
  · positivity
  · intro h
    have t0 : x 0 - x 1/2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 5 - x 2/2), sq_nonneg (x 4 - x 3/2), sq_nonneg (x 3 - 2*x 2/3), sq_nonneg (x 2)]
    have t1 : x 1 - 2*x 2/3 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 5 - x 2/2), sq_nonneg (x 4 - x 3/2), sq_nonneg (x 3 - 2*x 2/3), sq_nonneg (x 2)]
    have t2 : x 5 - x 2/2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 5 - x 2/2), sq_nonneg (x 4 - x 3/2), sq_nonneg (x 3 - 2*x 2/3), sq_nonneg (x 2)]
    have t3 : x 4 - x 3/2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 5 - x 2/2), sq_nonneg (x 4 - x 3/2), sq_nonneg (x 3 - 2*x 2/3), sq_nonneg (x 2)]
    have t4 : x 3 - 2*x 2/3 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 5 - x 2/2), sq_nonneg (x 4 - x 3/2), sq_nonneg (x 3 - 2*x 2/3), sq_nonneg (x 2)]
    have t5 : x 2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 5 - x 2/2), sq_nonneg (x 4 - x 3/2), sq_nonneg (x 3 - 2*x 2/3), sq_nonneg (x 2)]
    have z : x 2 = 0 := t5
    intro i
    fin_cases i <;> simp <;> linarith only [t0, t1, t2, t3, t4, t5]

lemma e7 (x : Fin 7 → ℝ) (hx : x ≠ 0) : intForm (adjE 7) x < 0 := by
  apply nd (adjE 7) x hx ((2)*(x 0 - x 1/2)^2 + (3/2)*(x 1 - 2*x 2/3)^2 + (2)*(x 6 - x 2/2)^2 + (2)*(x 5 - x 4/2)^2 + (3/2)*(x 4 - 2*x 3/3)^2 + (4/3)*(x 3 - 3*x 2/4)^2 + (1/12)*(x 2)^2)
  · simp [intForm, Finset.sum_filter, Fin.sum_univ_succ, adjE]
    ring
  · positivity
  · intro h
    have t0 : x 0 - x 1/2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 6 - x 2/2), sq_nonneg (x 5 - x 4/2), sq_nonneg (x 4 - 2*x 3/3), sq_nonneg (x 3 - 3*x 2/4), sq_nonneg (x 2)]
    have t1 : x 1 - 2*x 2/3 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 6 - x 2/2), sq_nonneg (x 5 - x 4/2), sq_nonneg (x 4 - 2*x 3/3), sq_nonneg (x 3 - 3*x 2/4), sq_nonneg (x 2)]
    have t2 : x 6 - x 2/2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 6 - x 2/2), sq_nonneg (x 5 - x 4/2), sq_nonneg (x 4 - 2*x 3/3), sq_nonneg (x 3 - 3*x 2/4), sq_nonneg (x 2)]
    have t3 : x 5 - x 4/2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 6 - x 2/2), sq_nonneg (x 5 - x 4/2), sq_nonneg (x 4 - 2*x 3/3), sq_nonneg (x 3 - 3*x 2/4), sq_nonneg (x 2)]
    have t4 : x 4 - 2*x 3/3 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 6 - x 2/2), sq_nonneg (x 5 - x 4/2), sq_nonneg (x 4 - 2*x 3/3), sq_nonneg (x 3 - 3*x 2/4), sq_nonneg (x 2)]
    have t5 : x 3 - 3*x 2/4 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 6 - x 2/2), sq_nonneg (x 5 - x 4/2), sq_nonneg (x 4 - 2*x 3/3), sq_nonneg (x 3 - 3*x 2/4), sq_nonneg (x 2)]
    have t6 : x 2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 6 - x 2/2), sq_nonneg (x 5 - x 4/2), sq_nonneg (x 4 - 2*x 3/3), sq_nonneg (x 3 - 3*x 2/4), sq_nonneg (x 2)]
    have z : x 2 = 0 := t6
    intro i
    fin_cases i <;> simp <;> linarith only [t0, t1, t2, t3, t4, t5, t6]

lemma e8 (x : Fin 8 → ℝ) (hx : x ≠ 0) : intForm (adjE 8) x < 0 := by
  apply nd (adjE 8) x hx ((2)*(x 0 - x 1/2)^2 + (3/2)*(x 1 - 2*x 2/3)^2 + (2)*(x 7 - x 2/2)^2 + (2)*(x 6 - x 5/2)^2 + (3/2)*(x 5 - 2*x 4/3)^2 + (4/3)*(x 4 - 3*x 3/4)^2 + (5/4)*(x 3 - 4*x 2/5)^2 + (1/30)*(x 2)^2)
  · simp [intForm, Finset.sum_filter, Fin.sum_univ_succ, adjE]
    ring
  · positivity
  · intro h
    have t0 : x 0 - x 1/2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 7 - x 2/2), sq_nonneg (x 6 - x 5/2), sq_nonneg (x 5 - 2*x 4/3), sq_nonneg (x 4 - 3*x 3/4), sq_nonneg (x 3 - 4*x 2/5), sq_nonneg (x 2)]
    have t1 : x 1 - 2*x 2/3 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 7 - x 2/2), sq_nonneg (x 6 - x 5/2), sq_nonneg (x 5 - 2*x 4/3), sq_nonneg (x 4 - 3*x 3/4), sq_nonneg (x 3 - 4*x 2/5), sq_nonneg (x 2)]
    have t2 : x 7 - x 2/2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 7 - x 2/2), sq_nonneg (x 6 - x 5/2), sq_nonneg (x 5 - 2*x 4/3), sq_nonneg (x 4 - 3*x 3/4), sq_nonneg (x 3 - 4*x 2/5), sq_nonneg (x 2)]
    have t3 : x 6 - x 5/2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 7 - x 2/2), sq_nonneg (x 6 - x 5/2), sq_nonneg (x 5 - 2*x 4/3), sq_nonneg (x 4 - 3*x 3/4), sq_nonneg (x 3 - 4*x 2/5), sq_nonneg (x 2)]
    have t4 : x 5 - 2*x 4/3 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 7 - x 2/2), sq_nonneg (x 6 - x 5/2), sq_nonneg (x 5 - 2*x 4/3), sq_nonneg (x 4 - 3*x 3/4), sq_nonneg (x 3 - 4*x 2/5), sq_nonneg (x 2)]
    have t5 : x 4 - 3*x 3/4 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 7 - x 2/2), sq_nonneg (x 6 - x 5/2), sq_nonneg (x 5 - 2*x 4/3), sq_nonneg (x 4 - 3*x 3/4), sq_nonneg (x 3 - 4*x 2/5), sq_nonneg (x 2)]
    have t6 : x 3 - 4*x 2/5 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 7 - x 2/2), sq_nonneg (x 6 - x 5/2), sq_nonneg (x 5 - 2*x 4/3), sq_nonneg (x 4 - 3*x 3/4), sq_nonneg (x 3 - 4*x 2/5), sq_nonneg (x 2)]
    have t7 : x 2 = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.mp
      apply le_antisymm _ (sq_nonneg _)
      nlinarith only [h, sq_nonneg (x 0 - x 1/2), sq_nonneg (x 1 - 2*x 2/3), sq_nonneg (x 7 - x 2/2), sq_nonneg (x 6 - x 5/2), sq_nonneg (x 5 - 2*x 4/3), sq_nonneg (x 4 - 3*x 3/4), sq_nonneg (x 3 - 4*x 2/5), sq_nonneg (x 2)]
    have z : x 2 = 0 := t7
    intro i
    fin_cases i <;> simp <;> linarith only [t0, t1, t2, t3, t4, t5, t6, t7]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05878.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
    refine ⟨OMA_H_S.dd m, fun b s h => ?_⟩
    refine OMA_H_S.triv _ b s h ⟨m+1, by omega⟩ ⟨m, by omega⟩ ⟨m+2, by omega⟩ ⟨m+3, by omega⟩ ?_
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (fun step => OMA_H_S.conn _ b (m+1) (by omega) ?_ ?_ step) ?_ ?_ ?_
    · ext w
      simp [OMA.S_arxiv_2404_05878.adjD, Fin.ext_iff]
      omega
    · intro u v h1 h2
      simp only [OMA.S_arxiv_2404_05878.adjD]; omega
    · intro u v h1 h2
      simp only [OMA.S_arxiv_2404_05878.adjD]; omega
    all_goals simp [OMA.S_arxiv_2404_05878.adjD]
  · intro k hk
    have T : ∀ b s : Fin k → ℤ, OMA.S_arxiv_2404_05878.isComplementData (OMA.S_arxiv_2404_05878.adjE k) b s → b = 0 ∧ s = 0 := by
      intro b s h
      have : 6 ≤ k := by omega
      refine OMA_H_S.triv _ b s h ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨k-1, by omega⟩ ?_
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (fun step => OMA_H_S.conn _ b 2 (by omega) ?_ ?_ step) ?_ ?_ ?_
      · ext w
        simp [OMA.S_arxiv_2404_05878.adjE, Fin.ext_iff]
        omega
      · intro u v h1 h2
        simp only [OMA.S_arxiv_2404_05878.adjE]; omega
      · intro u v h1 h2
        simp only [OMA.S_arxiv_2404_05878.adjE]; omega
      all_goals (simp [OMA.S_arxiv_2404_05878.adjE] <;> omega)
    refine ⟨?_, T⟩
    rcases hk with rfl | rfl | rfl
    · exact OMA_H_S.e6
    · exact OMA_H_S.e7
    · exact OMA_H_S.e8
  · intro n hn
    refine ⟨fun v => 2 - ((Finset.univ.filter (fun w => OMA.S_arxiv_2404_05878.adjA n v w)).card : ℤ), ?_, ?_, ?_⟩
    · intro v; simp
    · intro v
      have : (Finset.univ.filter (fun w => OMA.S_arxiv_2404_05878.adjA n v w)).card ≤ 2 := by
        have h2 : ((Finset.univ.filter (fun w => OMA.S_arxiv_2404_05878.adjA n v w)).image Fin.val) ⊆ {v.val + 1, v.val - 1} := by
          intro a ha
          rw [Finset.mem_image] at ha
          obtain ⟨w, hw, rfl⟩ := ha
          rw [Finset.mem_filter] at hw
          have h4 : v.val + 1 = w.val ∨ w.val + 1 = v.val := hw.2
          rw [Finset.mem_insert, Finset.mem_singleton]
          omega
        have h3 := Finset.card_le_card h2
        rw [Finset.card_image_of_injective _ Fin.val_injective] at h3
        exact h3.trans Finset.card_le_two
      dsimp only
      omega
    · intro v
      simp [OMA.S_arxiv_2404_05878.matVecInt]
