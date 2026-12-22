import Mathlib

/-!
# Concerning $(x,y) \mapsto (x^{\frac{n}{r}+1}y + A,\mu x^{-\frac{n}{r}}+B)$

Source: https://mathoverflow.net/questions/335655
Credit: @Aryan-Poonacha

The question asks ‘Is necessarily $A \in k[x^{1/r},x^{-1/r}]$ and $B=0$?’
The coefficient of index (i,j) multiplies x^(i/r)y^j. The hypothesis on the leading terms uses the weight i−rj, which is r times the specified weight. The Jacobian expands by differentiating monomials. Question 2, about the Weyl algebra, is omitted.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_335655

abbrev Expansion := (ℤ × ℕ) →₀ ℂ

def below (r : ℕ) (P : Expansion) (w : ℤ) : Prop :=
  ∀ (i : ℤ) (j : ℕ), P (i, j) ≠ 0 → i - (r : ℤ) * (j : ℤ) < w

noncomputable def jac (r : ℕ) (P Q : Expansion) : Expansion :=
  P.sum fun a u => Q.sum fun b v =>
    Finsupp.single (a.1 + b.1 - (r : ℤ), a.2 + b.2 - 1)
      ((((a.1 : ℂ) * (b.2 : ℂ) - (a.2 : ℂ) * (b.1 : ℂ)) / (r : ℂ)) * u * v)

theorem main :
    ¬ (∀ (r : ℕ) (n : ℤ) (lam mu : ℂ) (A B : Expansion),
      0 < r → n ≠ 0 → lam ≠ 0 → mu ≠ 0 →
      below r A n → below r B (-n) →
      (∃ c : ℂ, c ≠ 0 ∧
        jac r (Finsupp.single (n + (r : ℤ), 1) lam + A)
          (Finsupp.single (-n, 0) mu + B) = Finsupp.single (0, 0) c) →
      (∀ (i : ℤ) (j : ℕ), 0 < j → A (i, j) = 0) ∧ B = 0) := by
  sorry

end OMA.S_mo_335655
