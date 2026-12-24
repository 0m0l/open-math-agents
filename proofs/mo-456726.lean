import OMAStatements.S_mo_456726
import Mathlib

namespace OMA.MO456726

open OMA.S_mo_456726

open OMA.S_mo_456726

theorem main' : 
    ∀ (A : Type) (X : A → Prop) (add : A → A → A)
      (van : Fin 4 → A → Prop) (jet : Fin 4 → A → A → Prop)
      (N : Nat) (r t : List A → Nat) (u : List A → Fin 4 → Nat),
    (∀ x x' y, add x y = add x' y → x = x') →
    r [] = 0 → (∀ x L, r (x::L) ≤ r L + 5) →
    (∀ x L, X x → r (x::L) ≤ r L + 1) →
    (∀ x x' y y', add x y = add x' y' → r [y',y,x,x'] ≤ r [y,x,x']) →
    (∀ L, 4*N ≤ r L + t L) →
    (∀ L, t L ≤ u L 0 + u L 1 + u L 2 + u L 3) →
    (∀ L i y y', y ∈ L → y' ∈ L → y ≠ y' →
      van i y → van i y' → u L i + 2 ≤ N) →
    (∀ L i x y, x ∈ L → y ∈ L → X x →
      van i y → jet i x y → u L i + 2 ≤ N) →
    let Y := fun y => ∀ i, van i y
    (∀ x x' y y', X x → X x' → Y y → Y y' →
      add x y = add x' y' → x = x' ∧ y = y') ∧
    ∀ x y, X x → Y y → ¬ (∀ i, jet i x y)
    := by
  intro A X add van jet N r t u hcancel hr0 hr5 hr1 hradd hN ht hvan hjet Y
  refine ⟨?_, ?_⟩
  · intro x x' y y' hx hx' hy hy' hadd
    by_cases hyy : y = y'
    · rw [hyy] at hadd
      exact ⟨hcancel x x' y' hadd, hyy⟩
    · exfalso
      have hu : ∀ i, u [y', y, x, x'] i + 2 ≤ N := by
        intro i
        exact hvan [y', y, x, x'] i y y' (by simp) (by simp) hyy (hy i) (hy' i)
      have h1 := hN [y', y, x, x']
      have h2 := ht [y', y, x, x']
      have h3 := hradd x x' y y' hadd
      have h4 := hr5 y [x, x']
      have h5 := hr1 x [x'] hx
      have h6 := hr1 x' [] hx'
      have u0 := hu 0
      have u1 := hu 1
      have u2 := hu 2
      have u3 := hu 3
      omega
  · intro x y hx hy hjetall
    have hu : ∀ i, u [x, y] i + 2 ≤ N := by
      intro i
      exact hjet [x, y] i x y (by simp) (by simp) hx (hy i) (hjetall i)
    have h1 := hN [x, y]
    have h2 := ht [x, y]
    have h5 := hr1 x [y] hx
    have h4 := hr5 y []
    have u0 := hu 0
    have u1 := hu 1
    have u2 := hu 2
    have u3 := hu 3
    omega

end OMA.MO456726

theorem OMA.solution : type_of% @OMA.S_mo_456726.main := by
  exact OMA.MO456726.main'
