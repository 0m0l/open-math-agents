import Mathlib

namespace OMA.S_mo_390331

structure TropicalAffine where
  i : ℤ
  j : ℤ
  c : ℝ

def IsTropicalPolynomial (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ S : Finset TropicalAffine, S.Nonempty ∧
    ∀ p : ℝ × ℝ,
      (∀ q ∈ S, f p ≤ (q.i : ℝ) * p.1 + (q.j : ℝ) * p.2 + q.c) ∧
      ∃ q ∈ S, f p = (q.i : ℝ) * p.1 + (q.j : ℝ) * p.2 + q.c

def IsTropicalRational (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ g h : ℝ × ℝ → ℝ, IsTropicalPolynomial g ∧ IsTropicalPolynomial h ∧
    ∀ p : ℝ × ℝ, f p = g p - h p

def TropConic : Set (Fin 4 → ℝ) :=
  {p | (p 0 + 2 * p 2 = p 1 + 2 * p 3 ∧ p 0 + 2 * p 2 ≤ 0) ∨
       (p 0 + 2 * p 2 = 0 ∧ 0 ≤ p 1 + 2 * p 3) ∨
       (p 1 + 2 * p 3 = 0 ∧ 0 ≤ p 0 + 2 * p 2)}

def sectionGraph (X Y : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | ![p.1, p.2, X p, Y p] ∈ TropConic}

theorem main :
    ∀ (X Y : ℝ × ℝ → ℝ),
      IsTropicalRational X → IsTropicalRational Y →
        interior (sectionGraph X Y) = ∅ := by
  sorry

end OMA.S_mo_390331
