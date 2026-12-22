import OMAStatements.S_arxiv_2511_22346
import Mathlib

/-!
# Switching classes on rectangular rook boards

`Placement m n k = Footprint m n k × Perm (Fin k)`.  Two placements are related by `Switch`
when they share a footprint and their permutations differ by one transposition.  Every
permutation is a product of transpositions, so the class of `(f, σ)` is the whole fibre over
`f`, of size `k!`; hence `|Placement| = k! * |Quot Switch|`.
-/

open OMA.S_arxiv_2511_22346

namespace Arxiv251122346

lemma mk_eq_one (m n k : ℕ) (f : Footprint m n k) (σ : Equiv.Perm (Fin k)) :
    Quot.mk (Switch m n k) (f, σ) = Quot.mk (Switch m n k) (f, 1) := by
  have hs : Submonoid.closure {τ : Equiv.Perm (Fin k) | τ.IsSwap} = ⊤ :=
    Equiv.Perm.mclosure_isSwap
  refine Submonoid.induction_of_closure_eq_top_left
    (s := {τ : Equiv.Perm (Fin k) | τ.IsSwap}) hs σ ?_ ?_
  · rfl
  · rintro a ha b hb
    obtain ⟨i, j, hij, rfl⟩ := ha
    have hstep : Quot.mk (Switch m n k) (f, b) =
        Quot.mk (Switch m n k) (f, Equiv.swap i j * b) :=
      Quot.sound ⟨rfl, i, j, hij, rfl⟩
    exact hstep.symm.trans hb

noncomputable def quotEquiv (m n k : ℕ) : Quot (Switch m n k) ≃ Footprint m n k where
  toFun := Quot.lift (fun p : Placement m n k => p.1) (fun _ _ h => h.1)
  invFun f := Quot.mk _ (f, 1)
  left_inv x := by
    induction x using Quot.ind with
    | mk p => exact (mk_eq_one m n k p.1 p.2).symm
  right_inv f := rfl

end Arxiv251122346

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_22346.main := by
  intro m n k hkm hkn
  have hperm : Nat.card (Equiv.Perm (Fin k)) = k.factorial := by
    rw [Nat.card_perm, Nat.card_fin]
  have h1 : Nat.card (Placement m n k) = k.factorial * Nat.card (Footprint m n k) := by
    rw [Placement, Nat.card_prod, hperm]
    ring
  have h2 : Nat.card (Quot (Switch m n k)) = Nat.card (Footprint m n k) := by
    rw [Nat.card_congr (Arxiv251122346.quotEquiv m n k)]
  rw [h1, h2]
