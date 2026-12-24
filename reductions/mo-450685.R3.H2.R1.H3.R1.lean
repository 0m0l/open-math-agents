import OMAReductions.R_mo_450685_R3_H2_R1

/-!
# Ordering and parity split for the separated Diophantine `K_{3,3}` problem

Reduction of `OMA.R_mo_450685_R3_H2_R1.H3`:
1. Proves unconditionally that any injective `a : Fin 3 → ℕ` can be sorted in strictly increasing
   order `a 0 < a 1 < a 2` while preserving all hypotheses and the conclusion.
2. Uses the resulting ordering to extract the explicit extreme-pair gap and splits into:
   - `H1`: monochromatic parity (`a 0 % 2 = a 1 % 2 ∧ a 1 % 2 = a 2 % 2`), giving
     `32 * a 0 * a 2 < (a 0 - a 2)^2`;
   - `H2`: mixed parity (`¬ (a 0 % 2 = a 1 % 2 ∧ a 1 % 2 = a 2 % 2)`), giving
     `12 * a 0 * a 2 < (a 0 - a 2)^2`.
-/

namespace OMA.R_mo_450685_R3_H2_R1_H3_R1

private lemma exists_sort_fin3 (a : Fin 3 → ℕ) (ha : Function.Injective a) :
    ∃ σ : Equiv.Perm (Fin 3), a (σ 0) < a (σ 1) ∧ a (σ 1) < a (σ 2) := by
  have h01 : a 0 ≠ a 1 := ha.ne (by decide)
  have h02 : a 0 ≠ a 2 := ha.ne (by decide)
  have h12 : a 1 ≠ a 2 := ha.ne (by decide)
  by_cases c01 : a 0 < a 1
  · by_cases c12 : a 1 < a 2
    · exact ⟨Equiv.refl _, c01, c12⟩
    · by_cases c02 : a 0 < a 2
      · exact ⟨Equiv.swap 1 2, by change a 0 < a 2; omega, by change a 2 < a 1; omega⟩
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by change a 2 < a 0; omega, by change a 0 < a 1; omega⟩
  · by_cases c02 : a 0 < a 2
    · exact ⟨Equiv.swap 0 1, by change a 1 < a 0; omega, by change a 0 < a 2; omega⟩
    · by_cases c12 : a 1 < a 2
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by change a 1 < a 2; omega, by change a 2 < a 0; omega⟩
      · exact ⟨Equiv.swap 0 2, by change a 2 < a 1; omega, by change a 1 < a 0; omega⟩

/-- Ordered monochromatic-parity case with `32 * a 0 * a 2 < (a 0 - a 2)^2`. -/
def H1 : Prop :=
  ∀ a b : Fin 3 → ℕ,
    a 0 < a 1 → a 1 < a 2 →
    Function.Injective b → (∀ i j, a i ≠ b j) →
    (∀ i, 0 < a i) → (∀ j, 0 < b j) →
    (∀ i k, a k ≠ 4 * a i) → (∀ j k, b k ≠ 4 * b j) →
    (∀ i j, i ≠ j →
      (if a i%2 = a j%2 then (4:ℤ) else 2)*a i*a j < ((a i:ℤ)-a j)^2) →
    (a 0%2 = a 1%2 ∧ a 1%2 = a 2%2) →
    (32:ℤ)*a 0*a 2 < ((a 0:ℤ)-a 2)^2 →
    ¬ (∀ i j, IsSquare (a i*b j+1))

/-- Ordered mixed-parity case with `12 * a 0 * a 2 < (a 0 - a 2)^2`. -/
def H2 : Prop :=
  ∀ a b : Fin 3 → ℕ,
    a 0 < a 1 → a 1 < a 2 →
    Function.Injective b → (∀ i j, a i ≠ b j) →
    (∀ i, 0 < a i) → (∀ j, 0 < b j) →
    (∀ i k, a k ≠ 4 * a i) → (∀ j k, b k ≠ 4 * b j) →
    (∀ i j, i ≠ j →
      (if a i%2 = a j%2 then (4:ℤ) else 2)*a i*a j < ((a i:ℤ)-a j)^2) →
    ¬ (a 0%2 = a 1%2 ∧ a 1%2 = a 2%2) →
    (12:ℤ)*a 0*a 2 < ((a 0:ℤ)-a 2)^2 →
    ¬ (∀ i j, IsSquare (a i*b j+1))

theorem main : H1 → H2 → OMA.R_mo_450685_R3_H2_R1.H3 := by
  intro h1 h2 a b ha hb dis pa pb fa fb gap ext sq
  obtain ⟨σ, h01, h12⟩ := exists_sort_fin3 a ha
  let a' : Fin 3 → ℕ := fun i => a (σ i)
  have dis' : ∀ i j, a' i ≠ b j := fun i j => dis (σ i) j
  have pa' : ∀ i, 0 < a' i := fun i => pa (σ i)
  have fa' : ∀ i k, a' k ≠ 4 * a' i := fun i k => fa (σ i) (σ k)
  have gap' : ∀ i j, i ≠ j →
      (if a' i%2 = a' j%2 then (4:ℤ) else 2)*a' i*a' j < ((a' i:ℤ)-a' j)^2 :=
    fun i j hij => gap (σ i) (σ j) (σ.injective.ne hij)
  have sq' : ∀ i j, IsSquare (a' i * b j + 1) := fun i j => sq (σ i) j
  have hext' := ext (σ 0) (σ 1) (σ 2) h01 h12
  by_cases hmono : a' 0%2 = a' 1%2 ∧ a' 1%2 = a' 2%2
  · rw [if_pos hmono] at hext'
    exact h1 a' b h01 h12 hb dis' pa' pb fa' fb gap' hmono hext' sq'
  · rw [if_neg hmono] at hext'
    exact h2 a' b h01 h12 hb dis' pa' pb fa' fb gap' hmono hext' sq'

end OMA.R_mo_450685_R3_H2_R1_H3_R1
