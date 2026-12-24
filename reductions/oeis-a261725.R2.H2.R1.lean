import OMAReductions.R_oeis_a261725_R2

-- Reduction oeis-a261725.R2.H2.R1 of step oeis-a261725.R2.H2
-- Credit: @a458312

namespace OMA.R_oeis_a261725_R2_H2_R1

open OMA.S_oeis_a261725 Finset

/-!
## A finite list of starts and a one-digit extension problem

A child of x is a vertex whose smallest neighbor is x, obtained in
reverse by increasing a leading digit. A certificate for [0,N) lists
finitely many starts, including zero. For each one it gives an ordinary
greedy trail ending as soon as the desired coverage has been obtained
(or later). The list is closed under children of the start appearing
strictly before the final term of its trail. No terminal prediction
and no maximality check are needed.

H1 is a subtree pruning principle. The initial forced descent from
an arbitrary start reaches a last listed ancestor. Its listed trail
forces the desired visits, also in larger boxes.

H2 is the three-digit base. A certificate has 218 starts. The value
109 is sharp for that width since the scan from 279 omits 109.

H3 is the open growth problem. Can one more decimal place always
supply at least one further guaranteed value once the three-digit
threshold is reached? The bound is deliberately stronger than mere
unboundedness and is a sufficient condition. It is not assumed to be
equivalent to the original conjecture.
-/

def H1 : Prop :=
  let child := fun (x y : ℕ) => x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z
  let cert := fun (B N : ℕ) =>
    ∃ A : Finset ℕ, 0 ∈ A ∧ ∀ x ∈ A, ∃ (f : ℕ → ℕ) (b : ℕ),
      ((∀ i ≤ b, f i < B) ∧
       (∀ i ≤ b, ∀ j ≤ b, f i = f j → i = j) ∧
       (∀ i < b, Adj (f i) (f (i+1))) ∧
       ∀ i < b, ∀ y, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y) ∧
      f 0 = x ∧ (∀ m < N, ∃ j ≤ b, f j = m) ∧
      ∀ i < b, child x (f i) → f i ∈ A
  ∀ B N, cert B N → ∀ C ≥ B, ∀ (u : ℕ → ℕ) (T : ℕ),
    ((∀ i ≤ T, u i < C) ∧
     (∀ i ≤ T, ∀ j ≤ T, u i = u j → i = j) ∧
     (∀ i < T, Adj (u i) (u (i+1))) ∧
     ∀ i ≤ T, ∀ y < C, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
       i < T ∧ u (i+1) ≤ y) →
    ∀ m < N, ∃ i ≤ T, u i = m

def H2 : Prop :=
  let child := fun (x y : ℕ) => x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z
  let cert := fun (B N : ℕ) =>
    ∃ A : Finset ℕ, 0 ∈ A ∧ ∀ x ∈ A, ∃ (f : ℕ → ℕ) (b : ℕ),
      ((∀ i ≤ b, f i < B) ∧
       (∀ i ≤ b, ∀ j ≤ b, f i = f j → i = j) ∧
       (∀ i < b, Adj (f i) (f (i+1))) ∧
       ∀ i < b, ∀ y, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y) ∧
      f 0 = x ∧ (∀ m < N, ∃ j ≤ b, f j = m) ∧
      ∀ i < b, child x (f i) → f i ∈ A
  cert (10^3) 109

def H3 : Prop :=
  let child := fun (x y : ℕ) => x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z
  let cert := fun (B N : ℕ) =>
    ∃ A : Finset ℕ, 0 ∈ A ∧ ∀ x ∈ A, ∃ (f : ℕ → ℕ) (b : ℕ),
      ((∀ i ≤ b, f i < B) ∧
       (∀ i ≤ b, ∀ j ≤ b, f i = f j → i = j) ∧
       (∀ i < b, Adj (f i) (f (i+1))) ∧
       ∀ i < b, ∀ y, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y) ∧
      f 0 = x ∧ (∀ m < N, ∃ j ≤ b, f j = m) ∧
      ∀ i < b, child x (f i) → f i ∈ A
  ∀ d ≥ 3, ∀ N ≥ 109, cert (10^d) N → cert (10^(d+1)) (N+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261725_R2.H2 := by
  intro prune base grow
  let child := fun (x y : ℕ) => x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z
  let cert := fun (B N : ℕ) =>
    ∃ A : Finset ℕ, 0 ∈ A ∧ ∀ x ∈ A, ∃ (f : ℕ → ℕ) (b : ℕ),
      ((∀ i ≤ b, f i < B) ∧
       (∀ i ≤ b, ∀ j ≤ b, f i = f j → i = j) ∧
       (∀ i < b, Adj (f i) (f (i+1))) ∧
       ∀ i < b, ∀ y, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y) ∧
      f 0 = x ∧ (∀ m < N, ∃ j ≤ b, f j = m) ∧
      ∀ i < b, child x (f i) → f i ∈ A
  have all : ∀ t : ℕ, cert (10^(3+t)) (109+t) := by
    intro t
    induction t with
    | zero => exact base
    | succ t ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact grow (3+t) (by omega) (109+t) (by omega) ih
  intro m
  let d := 3+m
  have large : d < 10^d := (Nat.lt_two_pow_self (n:=d)).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 10) d)
  refine ⟨d,Ico d (d+10^d),lt_of_le_of_lt (Nat.le_add_left _ _) large,?_,?_⟩
  · intro f L _ _
    rw [Nat.card_Ico]
    omega
  intro k hk
  refine ⟨(mem_Ico.mp hk).1,?_⟩
  intro v P _ _ u T hu _
  exact prune (10^d) (109+m) (all m) (10^d) le_rfl u T hu m (by omega)

end OMA.R_oeis_a261725_R2_H2_R1
