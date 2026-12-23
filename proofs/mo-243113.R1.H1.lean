import OMAReductions.R_mo_243113_R1
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Credit: @bigdegenenergy. -/

-- Shortened: the three helper lemmas (eventually injective tail, compatible lift, limit
-- equivalence) are inlined into one proof; the tail uses that being a field is antitone.

theorem OMA.solution : OMA.R_mo_243113_R1.H1 := by
  intro R _ φ hpid hs
  obtain ⟨_, _⟩ := forall_and.1 hpid
  have hmax (j : ℕ) (h : (RingHom.ker (φ j)).IsMaximal) : (⊥ : Ideal (R j)).IsMaximal := by
    rw [← (Ideal.map_eq_bot_iff_le_ker (φ j)).2 le_rfl]
    exact h.map_of_surjective_of_ker_le (hs j) le_rfl
  have hker (j : ℕ) (h : (⊥ : Ideal (R (j + 1))).IsMaximal) : RingHom.ker (φ j) = ⊥ :=
    (h.eq_of_le (RingHom.ker_isPrime _).ne_top bot_le).symm
  have hP : Antitone fun j => (⊥ : Ideal (R j)).IsMaximal :=
    antitone_nat_of_succ_le fun j h => hmax j (hker j h ▸ h)
  obtain ⟨k, hk⟩ : ∃ k, ∀ j, k ≤ j → RingHom.ker (φ j) = ⊥ := by
    by_contra! H
    obtain ⟨j, -, hj⟩ := H 0
    obtain ⟨i, hi, hi'⟩ := H (j + 1)
    have := RingHom.ker_isPrime (φ i)
    exact hj (hker j (hP hi (hmax i (IsPrime.to_maximal_ideal hi'))))
  choose s hs' using hs
  refine ⟨k, ⟨.ofBijective ((Pi.evalRingHom R k).comp (Subring.subtype _)) ⟨fun x y hxy => ?_, fun a => ?_⟩⟩⟩
  · ext j
    rcases le_total k j with hj | hj
    · exact Nat.le_induction hxy (fun j hj ih =>
        (RingHom.injective_iff_ker_eq_bot _).2 (hk j hj) (by rw [x.2 j, y.2 j, ih])) j hj
    · exact Nat.decreasingInduction (fun i _ e => by rw [← x.2 i, ← y.2 i, e]) hxy hj
  · let x (j : ℕ) : R j := if h : k ≤ j then Nat.leRecOn h (s _) a else
      Nat.decreasingInduction (fun i _ => φ i) a (by omega : j ≤ k)
    refine ⟨⟨x, fun j => ?_⟩, by simp [x, Nat.leRecOn_self]⟩
    rcases lt_trichotomy (j + 1) k with h | rfl | h
    · simp only [x, dif_neg (show ¬k ≤ j by omega), dif_neg (show ¬k ≤ j + 1 by omega)]
      exact (Nat.decreasingInduction_succ_left _ _ _ _).symm
    · simp [x, Nat.leRecOn_self]
    · simp [x, h.le, Nat.le_of_lt_succ h, Nat.leRecOn_succ, hs']
