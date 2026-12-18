import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R2

-- Reduction LatinSquare.oddOrderLatinSquareTransversal.R2.H2.R1 of step LatinSquare.oddOrderLatinSquareTransversal.R2.H2
-- Credit: @MacChan1203

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1

/-
Motivation: Approximate characters in odd Latin squares without transversals
(itsdavis.com/solved-conjectures/results/ryser-latin-square/, December 2026).
The finite uniform constants below are new subgoals. An asymptotic inverse
theorem alone does not supply the small orders.
-/

/-- In a putative counterexample, extract approximate additive labels in
hundredths of a turn. Two large symbol classes are separated modulo 100. -/
def H1 : Prop :=
  ∀ (k : ℕ), Odd (k + 1) → ∀ L : LatinSquare (k + 1),
    ¬ (∃ a b : ℕ, a < (k + 1) ∧ b < (k + 1) ∧ (k + 1) = a * b ∧
      ∃ (R C S : (Fin a × Fin b) ≃ Fin (k + 1)) (Q : LatinSquare a)
        (B : Fin a → Fin a → LatinSquare b),
        ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →
    (∀ i : Fin k, L.mat i.castSucc i.castSucc = i.castSucc) →
    L.mat (Fin.last k) (Fin.last k) ≠ Fin.last k →
    (¬ ∃ σ, IsTransversal L σ) →
    ∃ (E : Finset (Fin (k+1) × Fin (k+1))) (A B : Finset (Fin (k+1)))
      (r c w : Fin (k+1) → ℤ),
      100 * E.card ≤ (k+1)^2 ∧ k+1 ≤ 20 * A.card ∧ k+1 ≤ 20 * B.card ∧
      (∀ a ∈ A, ∀ b ∈ B, ∀ t : ℤ,
        w a - w b - 100*t < -12 ∨ 12 < w a - w b - 100*t) ∧
      ∀ i j, (i,j) ∉ E → ∃ t : ℤ,
        -2 ≤ r i + c j - w (L.mat i j) - 100*t ∧
        r i + c j - w (L.mat i j) - 100*t ≤ 2

/-- Robust switching in a putative counterexample. After deleting one
percent of the cells, two triples with the same rows and columns can
exchange a symbol across any two large disjoint classes while retaining
the other two symbols. This condition makes no reference to phases. -/
def H2 : Prop :=
  ∀ (k : ℕ), Odd (k + 1) → ∀ L : LatinSquare (k + 1),
    ¬ (∃ a b : ℕ, a < (k + 1) ∧ b < (k + 1) ∧ (k + 1) = a * b ∧
      ∃ (R C S : (Fin a × Fin b) ≃ Fin (k + 1)) (Q : LatinSquare a)
        (B : Fin a → Fin a → LatinSquare b),
        ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →
    (∀ i : Fin k, L.mat i.castSucc i.castSucc = i.castSucc) →
    L.mat (Fin.last k) (Fin.last k) ≠ Fin.last k →
    (¬ ∃ σ, IsTransversal L σ) →
    ∀ (E : Finset (Fin (k+1) × Fin (k+1))) (A B : Finset (Fin (k+1))),
      100 * E.card ≤ (k+1)^2 → k+1 ≤ 20 * A.card → k+1 ≤ 20 * B.card →
      Disjoint A B →
      ∃ i j l x y z : Fin (k+1),
        (i,x) ∉ E ∧ (j,y) ∉ E ∧ (l,z) ∉ E ∧
        (i,y) ∉ E ∧ (j,z) ∉ E ∧ (l,x) ∉ E ∧
        L.mat i x ∈ A ∧ L.mat j z ∈ B ∧
        L.mat j y = L.mat l x ∧ L.mat l z = L.mat i y

/-- The alternating sum cancels all vertex potentials. The six rounding
errors cost at most twelve units, independently of the square order. -/
lemma six_errors (u v s x y z a b p q d e f g h m : ℤ)
    (h1 : -2 ≤ u+x-a-100*d ∧ u+x-a-100*d ≤ 2)
    (h2 : -2 ≤ v+y-p-100*e ∧ v+y-p-100*e ≤ 2)
    (h3 : -2 ≤ s+z-q-100*f ∧ s+z-q-100*f ≤ 2)
    (h4 : -2 ≤ u+y-q-100*g ∧ u+y-q-100*g ≤ 2)
    (h5 : -2 ≤ v+z-b-100*h ∧ v+z-b-100*h ≤ 2)
    (h6 : -2 ≤ s+x-p-100*m ∧ s+x-p-100*m ≤ 2) :
    ∃ t : ℤ, -12 ≤ a-b-100*t ∧ a-b-100*t ≤ 12 := by
  refine ⟨g+h+m-d-e-f, ?_, ?_⟩ <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2.H2 := by
  intro inverse switching k ho L hp hd hl
  by_contra hn
  obtain ⟨E,A,B,r,c,w,hE,hA,hB,sep,good⟩ := inverse k ho L hp hd hl hn
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hh := sep a ha a hb 0
    omega
  obtain ⟨i,j,l,x,y,z,hix,hjy,hlz,hiy,hjz,hlx,ha,hb,hp1,hq1⟩ :=
    switching k ho L hp hd hl hn E A B hE hA hB hab
  obtain ⟨d,hd1⟩ := good i x hix
  obtain ⟨e,he1⟩ := good j y hjy
  obtain ⟨f,hf1⟩ := good l z hlz
  obtain ⟨g,hg1⟩ := good i y hiy
  obtain ⟨h,hh1⟩ := good j z hjz
  obtain ⟨m,hm1⟩ := good l x hlx
  rw [← hp1] at hm1
  rw [← hq1] at hg1
  obtain ⟨t,lo,hi⟩ := six_errors (r i) (r j) (r l) (c x) (c y) (c z)
    (w (L.mat i x)) (w (L.mat j z)) (w (L.mat j y)) (w (L.mat l z))
    d e f g h m hd1 he1 hf1 hg1 hh1 hm1
  exact (sep _ ha _ hb t).elim (not_lt_of_ge lo) (not_lt_of_ge hi)

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H2_R1
