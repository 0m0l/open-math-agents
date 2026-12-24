import OMAStatements.S_oeis_a267970

/-!
Three subgoals suffice: the other seventeen starting values share a tail
with one of these six. A repeated value in an orbit gives a repeated
value in every tail, by iterating both sides of the equality.
-/

open Function OMA.S_oeis_a267970

namespace OMA.R_oeis_a267970_R2

private theorem shifted (f : ℕ → ℕ) (x d : ℕ) :
    Injective (fun k : ℕ => f^[k] x) ↔ Injective (fun k : ℕ => f^[k] (f^[d] x)) := by
  constructor
  · intro h a b hab
    change f^[a] (f^[d] x) = f^[b] (f^[d] x) at hab
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hab
    have eq : a + d = b + d := h hab
    omega
  · intro h a b hab
    change f^[a] x = f^[b] x at hab
    have hs : f^[d+a] x = f^[d+b] x := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, hab]
    rw [Nat.add_comm d a, Nat.add_comm d b, Function.iterate_add_apply,
      Function.iterate_add_apply] at hs
    exact h hs

private theorem nr_meets (f : ℕ → ℕ) (x y a b : ℕ)
    (h : f^[a] x = f^[b] y) (hy : Injective (fun k : ℕ => f^[k] y)) :
    Injective (fun k : ℕ => f^[k] x) := by
  apply (shifted f x a).mpr
  rw [h]
  exact (shifted f y b).mp hy

def H1 : Prop :=
  Injective (fun k : ℕ => T^[k] 7) ∧ Injective (fun k : ℕ => T^[k] 21)

def H2 : Prop :=
  Injective (fun k : ℕ => T^[k] 25) ∧ Injective (fun k : ℕ => T^[k] 37)

def H3 : Prop :=
  Injective (fun k : ℕ => T^[k] 41) ∧ Injective (fun k : ℕ => T^[k] 45)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a267970.main := by
  intro h1 h2 h3 n hn
  obtain ⟨h7, h21⟩ := h1
  obtain ⟨h25, h37⟩ := h2
  obtain ⟨h41, h45⟩ := h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
  · exact h7
  · exact nr_meets T 9 7 0 3 (by decide) h7
  · exact nr_meets T 11 7 4 0 (by decide) h7
  · exact nr_meets T 14 7 1 0 (by decide) h7
  · exact nr_meets T 18 7 0 2 (by decide) h7
  · exact h21
  · exact nr_meets T 22 7 5 0 (by decide) h7
  · exact nr_meets T 23 7 0 5 (by decide) h7
  · exact h25
  · exact nr_meets T 28 7 2 0 (by decide) h7
  · exact nr_meets T 29 7 0 8 (by decide) h7
  · exact nr_meets T 31 25 0 13 (by decide) h25
  · exact nr_meets T 35 7 9 0 (by decide) h7
  · exact nr_meets T 36 7 0 1 (by decide) h7
  · exact h37
  · exact nr_meets T 39 25 0 16 (by decide) h25
  · exact h41
  · exact nr_meets T 42 21 1 0 (by decide) h21
  · exact nr_meets T 44 7 6 0 (by decide) h7
  · exact h45
  · exact nr_meets T 46 7 0 4 (by decide) h7
  · exact nr_meets T 47 37 7 0 (by decide) h37
  · exact nr_meets T 49 25 0 19 (by decide) h25

end OMA.R_oeis_a267970_R2
