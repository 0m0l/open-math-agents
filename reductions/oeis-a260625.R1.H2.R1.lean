import OMAReductions.R_oeis_a260625_R1
import Mathlib

/-!
# A260625 at 7 modulo 8 via primitive slopes

Source https://oeis.org/A260625, statement @keiichisince1986-bot (#28272),
first split @loopstudioapp (#67478). Let t be a root of the quartic.
Writing t/x = p/q in lowest terms forces q² to divide x. The positive
difference p² - yzq² must then divide (3y + 13z)yz. For each y,z this
leaves finitely many right hand sides for the norm equation.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a260625_R1_H2_R1

/-- It suffices to cover the squarefree inputs in this residue class. -/
def H1 : Prop :=
  (∀ m : ℕ, Squarefree m → m % 8 = 7 →
    ∃ x y z w : ℕ, 0 < x ∧ z ≤ y ∧ m = x^2 + y^2 + z^2 + w^2 ∧
      IsSquare ((x + 3*y + 13*z)*x*y*z)) →
    ∀ m : ℕ, m % 8 = 7 →
    ∃ x y z w : ℕ, 0 < x ∧ z ≤ y ∧ m = x^2 + y^2 + z^2 + w^2 ∧
      IsSquare ((x + 3*y + 13*z)*x*y*z)

/-- For positive x,y,z this parametrization is exact in both directions. -/
def H2 : Prop := ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
  (IsSquare ((x + 3*y + 13*z)*x*y*z) ↔
   ∃ p q k d : ℕ, 0 < q ∧ 0 < k ∧ 0 < d ∧ Nat.Coprime p q ∧
     p^2 = y*z*q^2 + d ∧ k*d = (3*y + 13*z)*y*z ∧ x = q^2*k)

/-- Initial segment, including inputs with square factors. -/
def H3 : Prop := ∀ n : ℕ, n % 8 = 7 → n ≤ 131071 →
  ∃ x y z w : ℕ, 0 < x ∧ z ≤ y ∧ n = x^2 + y^2 + z^2 + w^2 ∧
    IsSquare ((x + 3*y + 13*z)*x*y*z)

/-- Open divisor and norm problem beyond the initial segment. -/
def H4 : Prop := ∀ m : ℕ, Squarefree m → m % 8 = 7 → 131071 < m →
  ∃ y z w p q k d : ℕ, 0 < z ∧ z ≤ y ∧ 0 < q ∧ 0 < k ∧ 0 < d ∧
    Nat.Coprime p q ∧ p^2 = y*z*q^2 + d ∧ k*d = (3*y + 13*z)*y*z ∧
    m = (q^2*k)^2 + y^2 + z^2 + w^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a260625_R1.H2 := by
  intro lift parametrization finitePart large
  apply lift
  intro m sf hm
  rcases le_or_gt m 131071 with h | h
  · exact finitePart m hm h
  obtain ⟨y,z,w,p,q,k,d,hz,hle,hq,hk,hd,hcop,hp,he,eq⟩ := large m sf hm h
  have hx : 0 < q^2*k := by positivity
  exact ⟨_,y,z,w,hx,hle,eq,(parametrization _ y z hx (hz.trans_le hle) hz).mpr
    ⟨p,q,k,d,hq,hk,hd,hcop,hp,he,rfl⟩⟩

end OMA.R_oeis_a260625_R1_H2_R1
