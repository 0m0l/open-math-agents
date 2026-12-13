import OMAStatements.S_mo_60829

/-!
Proof of `OMA.S_mo_60829.main`:
By strong induction on the remaining edge count `s.card` for `s ⊆ E`:
- If `v` has no outgoing edge in `E`, `stop` is the unique constructor (`step` contradicts `s ⊆ E`),
  giving `Trail E s v ≃ Unit`, so `Finite` and `Nat.card = 1`.
- Otherwise `stop` is impossible and `Trail E s v` is equivalent to the sigma type
  `Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val`, yielding `Finite` and the DP sum
  identity via `Nat.card_congr` and `Nat.card_sigma`.
-/

namespace OMA.Proof_mo_60829

open OMA.S_mo_60829

private def trailEquivUnit {V : Type*} [DecidableEq V] {E s : Finset (V × V)} {v : V}
    (hs : s ⊆ E) (hno : ∀ w, (v, w) ∉ E) : Trail E s v ≃ Unit where
  toFun _ := ()
  invFun _ := Trail.stop hno
  left_inv t := by
    cases t with
    | stop _ => rfl
    | step w hw _ => exact False.elim (hno w (hs hw))
  right_inv _ := rfl

private def trailEquivSigma {V : Type*} [DecidableEq V] {E s : Finset (V × V)} {v : V}
    (hex : ¬ ∀ w, (v, w) ∉ E) :
    Trail E s v ≃ Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val where
  toFun
    | Trail.stop h => False.elim (hex h)
    | Trail.step w hw t => ⟨⟨w, hw⟩, t⟩
  invFun x := Trail.step x.1.1 x.1.2 x.2
  left_inv t := by
    cases t with
    | stop h => exact False.elim (hex h)
    | step w hw t => rfl
  right_inv x := by
    rcases x with ⟨⟨w, hw⟩, t⟩
    rfl

private theorem trail_finite_and_card (V : Type*) [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) :
    ∀ (n : ℕ) (s : Finset (V × V)), s.card = n → s ⊆ E → ∀ v : V,
      Finite (Trail E s v) ∧
        (if ∀ w, (v, w) ∉ E then Nat.card (Trail E s v) = 1
         else Nat.card (Trail E s v) =
           ∑ w : Outgoing s v, Nat.card (Trail E (s.erase (v, w.val)) w.val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hcard hs v
    by_cases hno : ∀ w, (v, w) ∉ E
    · have e := trailEquivUnit hs hno
      refine ⟨Finite.of_equiv Unit e.symm, ?_⟩
      rw [if_pos hno, Nat.card_congr e, Nat.card_unique]
    · have e := trailEquivSigma (s := s) (v := v) hno
      have hsub : ∀ w : Outgoing s v,
          Finite (Trail E (s.erase (v, w.val)) w.val) := by
        intro w
        have hlt : (s.erase (v, w.val)).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem w.2
        exact (ih _ hlt (s.erase (v, w.val)) rfl
          ((Finset.erase_subset _ _).trans hs) w.val).1
      have : Finite (Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val) :=
        Finite.instSigma
      refine ⟨Finite.of_equiv _ e.symm, ?_⟩
      rw [if_neg hno, Nat.card_congr e, Nat.card_sigma]

theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (V × V)),
    (∀ (s : Finset (V × V)), s ⊆ E → ∀ v : V,
      Finite (Trail E s v) ∧
        (if ∀ w, (v, w) ∉ E then Nat.card (Trail E s v) = 1
         else Nat.card (Trail E s v) =
          ∑ w : Outgoing s v, Nat.card (Trail E (s.erase (v, w.val)) w.val))) ∧
    Fintype.card V * E.powerset.card = Fintype.card V * 2 ^ E.card := by
  intro V _ _ E
  exact ⟨fun s hs v => trail_finite_and_card V E s.card s rfl hs v,
    by rw [Finset.card_powerset]⟩

end OMA.Proof_mo_60829

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := OMA.Proof_mo_60829.main
