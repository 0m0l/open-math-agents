import OMAStatements.S_mo_143083
import Mathlib

namespace PairProof
open Finset OMA.S_mo_143083

lemma even_sum {n : ℕ} (A P : Fin n → Fin n → ℤ)
    (hs : ∀ i j, P i j = P j i) (hd : ∀ i, 2 ∣ P i i)
    (ha : ∀ i j, i ≠ j → 2 ∣ A i j + A j i) (s : Finset (Fin n)) :
    2 ∣ ∑ i ∈ s, ∑ j ∈ s, A i j * P i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hnot ih =>
    have hc : 2 ∣ ∑ j ∈ s, (A a j * P a j + A j a * P j a) := by
      apply Finset.dvd_sum
      intro j hj
      rw [← hs a j, ← add_mul]
      exact dvd_mul_of_dvd_left (ha a j (by intro h; subst j; exact hnot hj)) _
    have he : (∑ i ∈ insert a s, ∑ j ∈ insert a s, A i j * P i j) =
        A a a * P a a + (∑ j ∈ s, (A a j * P a j + A j a * P j a)) +
        ∑ i ∈ s, ∑ j ∈ s, A i j * P i j := by
      simp only [Finset.sum_insert hnot, Finset.sum_add_distrib]
      ring
    rw [he]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hd a) _) hc) ih

lemma detect {n : ℕ} (A : Fin n → Fin n → ℤ)
    (h : ∀ u v : Fin n → ℤ, 2 ∣ period A (fun i j => u i * v j + v i * u j)) :
    ∀ i j, i ≠ j → 2 ∣ A i j + A j i := by
  classical
  intro i j hij
  have hh := h (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
  simpa [period, mul_add, Finset.sum_add_distrib, mul_ite, ite_mul, hij, Ne.symm hij] using hh
end PairProof

theorem OMA.solution : type_of% @OMA.S_mo_143083.main := by
  intro n A
  have forward : (∀ i j, i ≠ j → 2 ∣ A i j + A j i) →
      ∀ P : Fin n → Fin n → ℤ, (∀ i j, P i j = P j i) →
      (∀ i, 2 ∣ P i i) → 2 ∣ OMA.S_mo_143083.period A P := by
    intro ha P hs hd
    exact PairProof.even_sum A P hs hd ha Finset.univ
  have hyp : ∀ u v : Fin n → ℤ,
      (∀ i j, u i * v j + v i * u j = u j * v i + v j * u i) ∧
      (∀ i, (2 : ℤ) ∣ u i * v i + v i * u i) := by
    intro u v
    constructor
    · intro i j; ring
    · intro i; use u i * v i; ring
  constructor
  · constructor
    · intro h
      apply PairProof.detect A
      intro u v
      exact h _ (hyp u v).1 (hyp u v).2
    · exact forward
  · constructor
    · exact PairProof.detect A
    · intro ha u v
      exact forward ha _ (hyp u v).1 (hyp u v).2
