import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-
Orthogonal splittings of the tangent bundle of the unit sphere of dimension 15.

* H1: clutching. If the tangent bundle of the unit sphere of R^n is an orthogonal sum of continuous
  plane fields of ranks at most M, then the sphere has n - 1 - M orthonormal tangent vector fields.
* H2: the unit sphere of R^16 has no nine orthonormal tangent vector fields (Adams 1962; the radon
  number of 16 is 9, so eight fields are the maximum).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

open scoped BigOperators

/-- An orthogonal splitting of the tangent bundle of a sphere into plane fields of ranks at most M gives
n - 1 - M orthonormal tangent vector fields. -/
def H1 : Prop :=
  ∀ (n M p : ℕ) (m : Fin p → ℕ) (Q : Fin p → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
    2 ≤ n → (∀ s, m s ≤ M) →
    (∀ s, ContinuousOn (Q s) {u | ∑ i, u i * u i = 1}) →
    (∀ s u, ∑ i, u i * u i = 1 → (Q s u).transpose = Q s u) →
    (∀ s u, ∑ i, u i * u i = 1 → Q s u * Q s u = Q s u) →
    (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → Q s u * Q t u = 0) →
    (∀ u, ∑ i, u i * u i = 1 → ∑ s, Q s u = 1 - Matrix.vecMulVec u u) →
    (∀ s u, ∑ i, u i * u i = 1 → (Q s u).trace = m s) →
    ∃ w : Fin (n - 1 - M) → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0

/-- The unit sphere of R^16 has no nine orthonormal continuous tangent vector fields. -/
def H2 : Prop :=
  ¬ ∃ w : Fin 9 → (Fin 16 → ℝ) → (Fin 16 → ℝ),
    (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
    (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
    ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0

/-- The case of p plane fields, from the two hypotheses. -/
theorem fields (h1 : H1) (h2 : H2) (p : ℕ) (m : Fin p → ℕ)
    (Q : Fin p → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (q1 : ∀ s, ContinuousOn (Q s) {u | ∑ i, u i * u i = 1})
    (q2 : ∀ s u, ∑ i, u i * u i = 1 → (Q s u).transpose = Q s u)
    (q3 : ∀ s u, ∑ i, u i * u i = 1 → Q s u * Q s u = Q s u)
    (q4 : ∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → Q s u * Q t u = 0)
    (q5 : ∀ u, ∑ i, u i * u i = 1 → ∑ s, Q s u = 1 - Matrix.vecMulVec u u)
    (q6 : ∀ s u, ∑ i, u i * u i = 1 → (Q s u).trace = m s) : ∃ s, 7 ≤ m s := by
  by_contra hno
  push Not at hno
  exact h2 (h1 16 6 p m Q (by norm_num) (fun s => Nat.le_of_lt_succ (hno s)) q1 q2 q3 q4 q5 q6)

/-- The same statement for a splitting indexed by a finite set of real numbers and given only
on the unit sphere. -/
theorem split (h1 : H1) (h2 : H2) (σ : Finset ℝ) (m : ℝ → ℕ)
    (F : ℝ → {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} → Matrix (Fin 16) (Fin 16) ℝ)
    (hF : ∀ t ∈ σ, Continuous (F t))
    (h : ∀ u, (∀ t ∈ σ, (F t u).transpose = F t u ∧ F t u * F t u = F t u ∧
      (F t u).trace = (m t : ℝ)) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → F s u * F t u = 0) ∧
      ∑ t ∈ σ, F t u = 1 - Matrix.vecMulVec u.val u.val) :
    ∃ t ∈ σ, 7 ≤ m t := by
  classical
  let e : Fin σ.card ≃ σ := σ.equivFin.symm
  let Q : Fin σ.card → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ := fun s u =>
    if hu : ∑ i, u i * u i = 1 then F (e s) ⟨u, hu⟩ else 0
  have hQ : ∀ s u (hu : ∑ i, u i * u i = 1), Q s u = F (e s) ⟨u, hu⟩ := fun s u hu => dif_pos hu
  obtain ⟨s, hs⟩ := fields h1 h2 σ.card (fun s => m (e s)) Q
    (by
      intro s
      rw [continuousOn_iff_continuous_restrict]
      refine (hF _ (e s).property).congr fun u => ?_
      exact (hQ s u.val u.property).symm)
    (by intro s u hu; rw [hQ s u hu]; exact ((h ⟨u, hu⟩).1 _ (e s).property).1)
    (by intro s u hu; rw [hQ s u hu]; exact ((h ⟨u, hu⟩).1 _ (e s).property).2.1)
    (by
      intro s t u hst hu
      rw [hQ s u hu, hQ t u hu]
      exact (h ⟨u, hu⟩).2.1 _ (e s).property _ (e t).property
        fun hh => hst (e.injective (Subtype.ext hh)))
    (by
      intro u hu
      rw [← (h ⟨u, hu⟩).2.2, ← Finset.sum_coe_sort σ, ← e.sum_comp]
      exact Finset.sum_congr rfl fun s _ => hQ s u hu)
    (by intro s u hu; rw [hQ s u hu]; exact ((h ⟨u, hu⟩).1 _ (e s).property).2.2)
  exact ⟨e s, (e s).property, hs⟩

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 σ m F _ _ hF h
  exact split h1 h2 σ m F hF h

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
