import OMAStatements.S_arxiv_2404_05878
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2404_05878

lemma nd {m : ℕ} {adj : Fin m → Fin m → Prop} [DecidableRel adj]
    (x : Fin m → ℝ) (hx : x ≠ 0) (Q : ℝ) (h : intForm adj x = -Q)
    (hQ : 0 ≤ Q) (h0 : Q = 0 → ∀ i, x i = 0) : intForm adj x < 0 := by
  contrapose! hx
  exact funext (h0 (by linarith))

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
  apply nd x hx (f 0 ^2 + (∑ i ∈ Finset.range (m+1), (f i - f (i+1))^2)
    + (f (m+1) - f (m+2) - f (m+3))^2 + (f (m+2) - f (m+3))^2)
  · obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → ℝ, ∀ i j, G i j = (if i+1 = j ∧ j ≤ m+2 then f i * f j else 0)
        + if i = m+1 ∧ j = m+3 then f i * f j else 0 := ⟨_, fun _ _ => rfl⟩
    have key : ∀ v w : Fin (m+4), (if adjD (m+4) v w then x w else 0) * x v = G v w + G w v := by
      intro v w
      simp only [adjD, hf, hG]
      split_ifs <;> first | omega | ring1
    have hI : intForm (adjD (m+4)) x = -2 * ∑ v : Fin (m+4), f v.val ^2
        + ∑ v : Fin (m+4), ∑ w : Fin (m+4), (if adjD (m+4) v w then x w else 0) * x v := by
      unfold intForm
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_filter, ← Finset.sum_mul, hf v]
      ring
    have c1 : ∀ g : ℕ → ℕ → ℝ, ∑ v : Fin (m+4), ∑ w : Fin (m+4), g v w
        = ∑ i ∈ Finset.range (m+4), ∑ j ∈ Finset.range (m+4), g i j := by
      intro g
      rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (m+4), g i j)]
      exact Finset.sum_congr rfl (fun v _ => Fin.sum_univ_eq_sum_range (fun j => g v.val j) _)
    have c2 : ∑ i ∈ Finset.range (m+4), ∑ j ∈ Finset.range (m+4),
        (if i = m+1 ∧ j = m+3 then f i * f j else 0) = f (m+1) * f (m+3) := by
      simp [ite_and]
    rw [hI]
    simp only [key, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => f i ^2)]
    rw [Finset.sum_comm (f := fun (v w : Fin (m+4)) => G w v), c1 G]
    simp only [hG, Finset.sum_add_distrib, dsum, c2]
    have sq : ∀ k, ∑ i ∈ Finset.range (k+1), (f i - f (i+1))^2
        = 2 * (∑ i ∈ Finset.range (k+1), f i^2) - f 0^2 + f (k+1)^2 - 2 * ∑ i ∈ Finset.range (k+1), f i * f (i+1) := by
      intro k
      induction k with
      | zero => simp; ring
      | succ k ih =>
        simp only [Finset.sum_range_succ _ (k+1), ih]
        ring
    rw [sq m]
    simp only [Finset.sum_range_succ _ (m+3), Finset.sum_range_succ _ (m+2), Finset.sum_range_succ _ (m+1)]
    ring
  · positivity
  · intro h i
    simp (disch := positivity) [add_eq_zero_iff_of_nonneg] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at h1
    have hz : ∀ j ≤ m+1, f j = 0 := by
      intro j hj
      induction j with
      | zero => exact h0
      | succ j ih => simpa [ih (by omega)] using h1 j (by simp; omega)
    have := hz (m+1) le_rfl
    have := i.isLt
    rw [hf]
    obtain hi | hi | hi : i.val ≤ m+1 ∨ i.val = m+2 ∨ i.val = m+3 := by omega
    · exact hz _ hi
    all_goals rw [hi]; linarith

lemma triv {k : ℕ} {adj : Fin k → Fin k → Prop} [DecidableRel adj] {b s : Fin k → ℤ}
    (h : isComplementData adj b s) (c p q r : Fin k)
    (hc : Finset.univ.filter (fun w => adj c w) = {p, q, r}) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (conn : (∀ u v, adj u v → b u = 0 → b v = 0) → ∀ u, b u = 0 → ∀ v, b v = 0) : b = 0 ∧ s = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have step : ∀ u v, adj u v → b u = 0 → b v = 0 := by
    intro u v huv hu
    have e := h3 u
    unfold matVecInt at e
    have := Finset.single_le_sum (s := Finset.univ.filter (fun w => adj u w)) (fun w _ => (h1 w).1) (by simpa using huv)
    have := h2 u
    have := h1 v
    omega
  have all : ∀ v, b v = 0 := by
    by_cases hz : ∃ u, b u = 0
    · exact conn step _ hz.choose_spec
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
  exact ⟨funext all, funext fun v => by simpa [matVecInt, all] using h3 v⟩

lemma conn {k : ℕ} {adj : Fin k → Fin k → Prop} {b : Fin k → ℤ} (t : ℕ) (ht : t + 2 < k)
    (spine : ∀ u v : Fin k, u.val + 1 = v.val → v.val ≤ k-2 → adj u v ∧ adj v u)
    (br : ∀ u v : Fin k, u.val = t → v.val = k-1 → adj u v ∧ adj v u)
    (step : ∀ u v, adj u v → b u = 0 → b v = 0) (u : Fin k) (hu : b u = 0) (v : Fin k) : b v = 0 := by
  have key : ∀ j (hj : j < k), j ≤ k-2 → (b ⟨j, hj⟩ = 0 ↔ b ⟨0, by omega⟩ = 0) := by
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro hj hj2
      have := spine ⟨j, by omega⟩ ⟨j+1, hj⟩ rfl hj2
      rw [← ih (by omega) (by omega)]
      exact ⟨step _ _ this.2, step _ _ this.1⟩
  have z0 : b ⟨0, by omega⟩ = 0 := by
    by_cases h : u.val ≤ k-2
    · exact (key u.val u.isLt h).1 hu
    have := u.isLt
    exact (key t (by omega) (by omega)).1 (step _ _ (br ⟨t, by omega⟩ u rfl (by omega)).2 hu)
  by_cases h : v.val ≤ k-2
  · exact (key v.val v.isLt h).2 z0
  have := v.isLt
  exact step _ _ (br ⟨t, by omega⟩ v rfl (by omega)).1 ((key t (by omega) (by omega)).2 z0)

end OMA_H_S

open OMA.S_arxiv_2404_05878 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05878.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
    refine ⟨OMA_H_S.dd m, fun b s h => OMA_H_S.triv h ⟨m+1, by omega⟩ ⟨m, by omega⟩ ⟨m+2, by omega⟩ ⟨m+3, by omega⟩ ?_
      (by simp) (by simp) (by simp) (OMA_H_S.conn (m+1) (by omega) ?_ ?_)⟩
    · ext w
      simp [adjD, Fin.ext_iff]
      omega
    all_goals intros; simp only [adjD]; omega
  · intro k hk
    refine ⟨fun x hx => ?_, fun b s h => ?_⟩
    · rcases hk with rfl | rfl | rfl <;> [apply OMA_H_S.nd x hx ((2*x 0 - x 1)^2/2 + (3*x 1 - 2*x 2)^2/6 + (2*x 5 - x 2)^2/2 + (2*x 4 - x 3)^2/2 + (3*x 3 - 2*x 2)^2/6 + x 2^2/6); apply OMA_H_S.nd x hx ((2*x 0 - x 1)^2/2 + (3*x 1 - 2*x 2)^2/6 + (2*x 6 - x 2)^2/2 + (2*x 5 - x 4)^2/2 + (3*x 4 - 2*x 3)^2/6 + (4*x 3 - 3*x 2)^2/12 + x 2^2/12); apply OMA_H_S.nd x hx ((2*x 0 - x 1)^2/2 + (3*x 1 - 2*x 2)^2/6 + (2*x 7 - x 2)^2/2 + (2*x 6 - x 5)^2/2 + (3*x 5 - 2*x 4)^2/6 + (4*x 4 - 3*x 3)^2/12 + (5*x 3 - 4*x 2)^2/20 + x 2^2/30)] <;>
        first
        | positivity
        | (intro h i; simp (disch := positivity) [add_eq_zero_iff_of_nonneg] at h; fin_cases i <;> simp <;> linarith)
        | (simp [intForm, Finset.sum_filter, Fin.sum_univ_succ, adjE]; ring)
    have : 6 ≤ k := by omega
    refine OMA_H_S.triv h ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨k-1, by omega⟩ ?_
      (by simp) (by simp; omega) (by simp; omega) (OMA_H_S.conn 2 (by omega) ?_ ?_)
    · ext w
      simp [adjE, Fin.ext_iff]
      omega
    all_goals intros; simp only [adjE]; omega
  · intro n hn
    refine ⟨fun v => 2 - ((Finset.univ.filter (fun w => adjA n v w)).card : ℤ), fun v => by simp,
      fun v => ?_, fun v => by simp [matVecInt]⟩
    have : (Finset.univ.filter (fun w => adjA n v w)).card ≤ 2 :=
      (Finset.card_le_card_of_injOn Fin.val (t := {v.val+1, v.val-1})
        (fun w hw => by have := (Finset.mem_filter.1 hw).2; unfold adjA at this; simp; omega)
        Fin.val_injective.injOn).trans Finset.card_le_two
    dsimp only
    omega
